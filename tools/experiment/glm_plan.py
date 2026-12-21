"""Write the exploratory comparison manifest to stdout. No model calls."""
import json
import random
from pathlib import Path


def manifest():
    tasks = json.loads(Path(__file__).with_name("tasksets.json").read_text())
    rng = random.Random(20261221)
    blocks = []
    for workload in ("W1", "W2", "W3"):
        for task in tasks["workloads"][workload]["3"][:2]:
            arms = list("ABCD")
            rng.shuffle(arms)
            for rep, order in enumerate((arms, arms[::-1])):
                blocks.append({"taskset": task["id"], "repeat": rep,
                               "order": order, "runs": [
                                   f"glm-explore-{a}-{task['id']}-r{rep}" for a in order]})
    ids = [name for block in blocks for name in block["runs"]]
    if len(ids) != 48 or len(set(ids)) != 48:
        raise ValueError("expected 48 unique exploratory runs")
    return {"model": "zai-coding-plan/glm-5.3", "timeout_minutes": 45,
            "arms": {"A": "git-rebase", "B": "git-queue", "C": "mochi", "D": "jj"},
            "blocks": blocks}


if __name__ == "__main__":
    print(json.dumps(manifest(), indent=2))
