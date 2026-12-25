"""Reads one file again and again until its stdin ends, then prints how often. Not part of any gate."""
import select, sys

reads = 0
while True:
    with open(sys.argv[1], "rb") as f:
        f.read()
    reads += 1
    if reads == 100:
        print("reading", flush=True)
    if reads % 20 == 0 and reads >= 200 and select.select([sys.stdin], [], [], 0)[0]:
        break
print(reads)
