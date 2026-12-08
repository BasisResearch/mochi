import Mochi.Remote.Server

/-!
# Several projects on one server (`docs/mochid.md`, "Projects")

The server hosts one store per project, each served by its own `mochid serve`
daemon (its own store lock, recovery and limits: the daemon proofs are about one
daemon and one store). The registry (`tools/site/mochid/projects`, installed as
`/etc/mochid/projects`) lists the projects, one per line:

    NAME PORT GITHUB-REPO BRANCH

`mochi` is the default project: `https://mochi.kirancodes.me` is the same as
`https://mochi.kirancodes.me/mochi`, so existing clients and URLs keep working.
A project's URL is `https://mochi.kirancodes.me/NAME`; a client sends its requests to
`URL/api/v1` (`Remote.endpoint`), so the server routes a path by its segments
(`route`):

* `api/REST` goes to `mochi`'s daemon, unchanged (`route_default`);
* `NAME/api/REST` goes to `NAME`'s daemon as `api/REST` (`route_project`);
  (`REST` is at least one segment, maybe empty: Caddy's `/api/*` matches `/api/` but
  not `/api`);
* nothing else goes to a daemon, and every routed path is one of those two
  (`route_sound`), so a project's requests reach its daemon and no other.

`parse` checks a registry: names are short, lower case, not the server's own paths
(`reserved`), unique, ports unique, and `mochi` is listed (`parse_valid`). Caddy does the
routing (`caddy` renders the rules, one `handle` per project); `tools/remote/projects_test.sh`
checks Caddy against `route` on the box.
-/

namespace Mochi.Remote.Projects

open Mochi.Remote (endpoint)

structure Project where
  name : String
  port : Nat
  github : String
  branch : String
  deriving Repr, DecidableEq, BEq

/-- The default project: the URL without a project path is its. -/
def defaultName : String := "mochi"

/-- First path segments the server uses itself (static pages, downloads, the build
cache, the forge's own files), which no project may be named. -/
def reserved : List String :=
  ["api", "dl", "build-cache", "index.html", "404.html", "forge.html", "forge.ok",
   "fleet.html", "experiment.html", "logo.svg", "static", "assets"]

def nameChar (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '-'

def validName (n : String) : Bool :=
  0 < n.length && n.length ≤ 32 && n.toList.all nameChar && n.toList.head? != some '-' &&
    !reserved.contains n

def validPort (p : Nat) : Bool := 1024 ≤ p && p < 65536

/-- A GitHub `owner/repo`, or `-` for no mirror. -/
def validRepo (r : String) : Bool :=
  r == "-" || (match r.splitOn "/" with
    | [o, n] => 0 < o.length && 0 < n.length &&
        (o.toList ++ n.toList).all fun c => c.isAlphanum || c == '-' || c == '_' || c == '.'
    | _ => false)

def validBranch (b : String) : Bool :=
  0 < b.length && b.length ≤ 64 && b.toList.all fun c => c.isAlphanum || c == '-' || c == '_' || c == '/' || c == '.'

/-- A registry the server accepts. -/
def Valid (ps : List Project) : Prop :=
  (∀ p ∈ ps, validName p.name ∧ validPort p.port ∧ validRepo p.github ∧ validBranch p.branch) ∧
  (ps.map (·.name)).Nodup ∧ (ps.map (·.port)).Nodup ∧ defaultName ∈ ps.map (·.name)

def lineOf (l : String) : Except String Project :=
  match (l.splitOn " ").filter (· ≠ "") with
  | [n, p, g, b] =>
    match p.toNat? with
    | none => .error s!"bad port in: {l}"
    | some port =>
      if !validName n then .error s!"bad project name {n} (lower case letters, digits, -; not one of {reserved})"
      else if !validPort port then .error s!"bad port {port} for {n}"
      else if !validRepo g then .error s!"bad GitHub repository {g} for {n} (owner/repo or -)"
      else if !validBranch b then .error s!"bad branch {b} for {n}"
      else .ok ⟨n, port, g, b⟩
  | _ => .error s!"a project line is: NAME PORT GITHUB-REPO BRANCH; got: {l}"

/-- The registry's lines (blank lines and `#` comments skipped), checked. -/
def parse (s : String) : Except String (List Project) := do
  let ls := (s.splitOn "\n").map (fun l => ((l.splitOn "#").headD "").trimAscii.toString) |>.filter (· ≠ "")
  let ps ← ls.mapM lineOf
  if !(ps.map (·.name)).Nodup then throw "a project name is listed twice"
  if !(ps.map (·.port)).Nodup then throw "a port is listed twice"
  if !(ps.map (·.name)).contains defaultName then throw s!"the default project {defaultName} is not listed"
  return ps

theorem lineOf_valid {l : String} {p : Project} (h : lineOf l = .ok p) :
    validName p.name ∧ validPort p.port ∧ validRepo p.github ∧ validBranch p.branch := by
  unfold lineOf at h
  split at h
  · rename_i n pt g b _
    split at h
    · simp at h
    · rename_i port _
      by_cases h1 : validName n = true <;> by_cases h2 : validPort port = true <;>
        by_cases h3 : validRepo g = true <;> by_cases h4 : validBranch b = true <;>
        simp_all <;> (subst h; simp_all)
  · simp at h

theorem mapM_lineOf {ls : List String} {qs : List Project} (h : ls.mapM lineOf = .ok qs) :
    ∀ q ∈ qs, ∃ l, lineOf l = .ok q := by
  induction ls generalizing qs with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; simp
  | cons l ls ih =>
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · simp at h
    · rename_i q hq
      split at h
      · simp at h
      · rename_i rs hrs
        simp only [Except.ok.injEq] at h
        subst h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨l, hq⟩
        · exact ih hrs x hx

/-- Every registry `parse` accepts is valid. -/
theorem parse_valid {s : String} {ps : List Project} (h : parse s = .ok ps) : Valid ps := by
  unfold parse at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · rename_i qs hq
    by_cases h1 : (qs.map (·.name)).Nodup <;> by_cases h2 : (qs.map (·.port)).Nodup <;>
      by_cases h3 : (qs.map (·.name)).contains defaultName = true <;>
      simp_all [throw, throwThe, MonadExceptOf.throw]
    have hn : ¬ (∀ x, x ∈ qs → ¬ x.name = defaultName) := fun hall => by
      obtain ⟨a, ha, hn⟩ := h3; exact hall a ha hn
    simp only [hn, ite_false, Except.ok.injEq] at h
    subst h
    refine ⟨fun p hp => ?_, h1, h2, ?_⟩
    · obtain ⟨l, hl⟩ := mapM_lineOf hq p hp
      exact lineOf_valid hl
    · obtain ⟨a, ha, hn⟩ := h3; exact List.mem_map.mpr ⟨a, ha, hn⟩

/-! ## Routing -/

def find (ps : List Project) (n : String) : Option Project := ps.find? (·.name == n)

/-- Where a request path (its segments, after the host) goes: a project's port and the
path its daemon sees. -/
def route (ps : List Project) : List String → Option (Nat × List String)
  | "api" :: r :: rest => (find ps defaultName).map fun p => (p.port, "api" :: r :: rest)
  | n :: "api" :: r :: rest => (find ps n).map fun p => (p.port, "api" :: r :: rest)
  | _ => none

theorem find_of_mem {ps : List Project} (hd : (ps.map (·.name)).Nodup) {p : Project} (hp : p ∈ ps) :
    find ps p.name = some p := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd
    simp only [find, List.find?_cons]
    rcases List.mem_cons.mp hp with rfl | hq
    · simp
    · have hne : q.name ≠ p.name := fun e => hd.1 ⟨p, hq, e.symm⟩
      have hb : (q.name == p.name) = false := by simp [hne]
      rw [hb]; exact ih hd.2 hq

theorem find_mem {ps : List Project} {n : String} {p : Project} (h : find ps n = some p) :
    p ∈ ps ∧ p.name = n := by
  unfold find at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The default project's API keeps its paths (existing clients and URLs). -/
theorem route_default {ps : List Project} (hv : Valid ps) (r : String) (rest : List String) :
    ∃ p ∈ ps, p.name = defaultName ∧ route ps ("api" :: r :: rest) = some (p.port, "api" :: r :: rest) := by
  obtain ⟨p, hp, hn⟩ := List.mem_map.mp hv.2.2.2
  refine ⟨p, hp, hn, ?_⟩
  simp [route, ← hn, find_of_mem hv.2.1 hp]

/-- A project's API, under its name, reaches its daemon. -/
theorem route_project {ps : List Project} (hv : Valid ps) {p : Project} (hp : p ∈ ps) (r : String)
    (rest : List String) :
    route ps (p.name :: "api" :: r :: rest) = some (p.port, "api" :: r :: rest) := by
  have hname : p.name ≠ "api" := by
    intro e; have := (hv.1 p hp).1; simp [validName, reserved, e] at this
  unfold route
  split
  all_goals simp_all
  rename_i heq
  obtain ⟨h1, -, -⟩ := heq
  exact ⟨p, h1 ▸ find_of_mem hv.2.1 hp, rfl⟩

/-- Every routed path is a project's API, under its name or (the default) bare, and
goes to that project's port with the path its daemon expects. -/
theorem route_sound {ps : List Project} {path : List String} {port : Nat} {path' : List String}
    (h : route ps path = some (port, path')) :
    ∃ p ∈ ps, port = p.port ∧ ∃ rest, path' = "api" :: rest ∧ rest ≠ [] ∧
      (path = p.name :: "api" :: rest ∨ (p.name = defaultName ∧ path = "api" :: rest)) := by
  unfold route at h
  split at h
  · rename_i r rest
    cases hf : find ps defaultName with
    | none => simp [hf] at h
    | some p =>
      simp [hf] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hp, hn⟩ := find_mem hf
      exact ⟨p, hp, rfl, r :: rest, rfl, by simp, Or.inr ⟨hn, rfl⟩⟩
  · rename_i n r rest _
    cases hf : find ps n with
    | none => simp [hf] at h
    | some p =>
      simp [hf] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hp, hn⟩ := find_mem hf
      exact ⟨p, hp, rfl, r :: rest, rfl, by simp, Or.inl (by rw [hn])⟩
  · simp at h

theorem inj_port : ∀ {ps : List Project}, (ps.map (·.port)).Nodup →
    ∀ {p q : Project}, p ∈ ps → q ∈ ps → p.port = q.port → p = q
  | [], _, _, _, hp, _, _ => by simp at hp
  | r :: rs, hd, p, q, hp, hq, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd ⟨q, hq', h.symm⟩ hd.1
    · exact absurd ⟨p, hp', h⟩ hd.1
    · exact inj_port hd.2 hp' hq' h

/-- Two projects never share a routed path: the route of `p`'s paths is `p`'s port, and
ports are unique. -/
theorem route_injective {ps : List Project} (hv : Valid ps) {p q : Project} (hp : p ∈ ps) (hq : q ∈ ps)
    (h : p.port = q.port) : p = q :=
  inj_port hv.2.2.1 hp hq h

/-! ## Where a project lives on the server -/

def storeOf (n : String) : String := s!"/srv/projects/{n}"
def mirrorOf (n : String) : String := s!"/srv/mirrors/{n}"

/-- The Caddy rules for the registry (inside the site block, before the static files):
each project's API under its name, stripped of it, to its daemon, and the client
downloads under its name (`mochi upgrade --remote URL/NAME`). -/
def caddy (ps : List Project) : String :=
  "# generated by `mochid projects caddy /etc/mochid/projects` (install.sh): do not edit\n" ++
  String.join (ps.map fun p =>
    s!"handle /{p.name}/api/* \{\n\turi strip_prefix /{p.name}\n\treverse_proxy 127.0.0.1:{p.port}\n}\n" ++
    s!"handle /{p.name}/dl/* \{\n\turi strip_prefix /{p.name}\n\troot * /var/www/mochi\n\tfile_server\n}\n")

/-- The client side: the project of a remote URL or of its endpoint (`URL/api/...`):
its one path segment before `api`, if any. -/
def projectOfUrl (url : String) : Option String :=
  let rest := match url.splitOn "://" with | [_, r] => r | _ => url
  match ((rest.splitOn "/").filter (· ≠ "")).drop 1 |>.takeWhile (· ≠ "api") with
  | [n] => if validName n then some n else none
  | _ => none

#guard projectOfUrl "https://mochi.kirancodes.me" == none
#guard projectOfUrl "https://mochi.kirancodes.me/" == none
#guard projectOfUrl "https://mochi.kirancodes.me/cove" == some "cove"
#guard projectOfUrl "https://mochi.kirancodes.me/cove/" == some "cove"
#guard projectOfUrl "http://127.0.0.1:7878" == none
#guard projectOfUrl "https://x/../etc" == none
#guard projectOfUrl "https://x/a/b" == none
#guard projectOfUrl "https://mochi.kirancodes.me/cove/api/v1" == some "cove"
#guard projectOfUrl "https://mochi.kirancodes.me/cove/api/v1/read" == some "cove"
#guard projectOfUrl "https://mochi.kirancodes.me/api/v1" == none
#guard projectOfUrl (endpoint "https://mochi.kirancodes.me/cove/") == some "cove"

def sample : String := "# NAME PORT GITHUB BRANCH\nmochi 7878 BasisResearch/mochi main\ncove 7879 kiranandcode/cove cove  # Kiran's\n\n"
#guard (parse sample).toOption == some [⟨"mochi", 7878, "BasisResearch/mochi", "main"⟩, ⟨"cove", 7879, "kiranandcode/cove", "cove"⟩]
#guard (parse "cove 7879 a/b c\n").toOption == none            -- no default project
#guard (parse "mochi 7878 a/b c\nmochi 7879 a/b c\n").toOption == none
#guard (parse "mochi 7878 a/b c\ncove 7878 a/b c\n").toOption == none
#guard (parse "mochi 7878 a/b c\ndl 7879 a/b c\n").toOption == none
#guard (parse "mochi 7878 a/b c\nCove 7879 a/b c\n").toOption == none
#guard (parse "mochi 7878 a/b c\ncove 80 a/b c\n").toOption == none
#guard (parse "mochi 7878 a/b;rm c\n").toOption == none
-- brute force: every path of up to three segments from the names in play routes as stated
#guard match parse sample with
  | .ok ps =>
    let segs := ["api", "mochi", "cove", "dl", "v1", "read", "x", ""]
    let paths := [[]] ++ segs.map ([·]) ++ (segs.flatMap fun a => segs.map ([a, ·])) ++
      (segs.flatMap fun a => segs.flatMap fun b => segs.map ([a, b, ·]))
    paths.all fun path => route ps path == (match path with
      | "api" :: r :: rs => some (7878, "api" :: r :: rs)
      | "mochi" :: "api" :: r :: rs => some (7878, "api" :: r :: rs)
      | "cove" :: "api" :: r :: rs => some (7879, "api" :: r :: rs)
      | _ => none)
  | .error _ => false

end Mochi.Remote.Projects
