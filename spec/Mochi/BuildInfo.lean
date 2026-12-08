/-!
# Which build this client is

A deploy stamps the Mochi change it checked out here before it builds
(`tools/site/mochid/deploy-from-mochi.sh`), and publishes the same number as
`dl/vN/head`, so `mochi upgrade` can tell a newer client of the same protocol from
this one (`Mochi.Remote.needsFetch`). A build from a workspace says 0: unknown, older
than any published build.
-/

namespace Mochi

/-- The change this client was built from (0: not a published build). -/
def buildChange : Nat := 0

end Mochi
