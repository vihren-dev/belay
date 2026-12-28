"""Disposable workers exercising failures in both phases of the supervisor."""

import os
import signal
import sys
import time
from pathlib import Path


def main() -> None:
    """Emit complete, stale, oversized and interrupted messages as requested."""
    mode = sys.argv[1]
    request = sys.stdin.read().splitlines()
    header = request[:4]
    status = "candidate" if request[1] == "search" else "yes"
    data = "[10, 7]"
    if mode == "stale":
        header[3] = "earlier"
    if mode == "verdict":
        status = "yes"
    if mode == "spoof":
        data = "import Evil"
    if mode == "flood":
        sys.stdout.write("x" * 2**21)
        return
    if mode == "burst":
        allocation = bytearray(128 << 20)
        data = str(len(allocation))
    reply = "\n".join(header + ["1", "2", "2", status, data, ""])
    if mode in ("partial", "hang", "late"):
        signal.signal(signal.SIGTERM, signal.SIG_IGN)
        if mode == "partial":
            sys.stdout.write(reply[:-2])
        if mode == "late":
            sys.stdout.write(reply)
        sys.stdout.flush()
        if mode == "hang":
            # A descendant that leaves the session must die with the group.
            if os.fork() == 0:
                os.setsid()
                time.sleep(20)
                return
        if len(sys.argv) > 2:
            Path(sys.argv[2]).touch()
        time.sleep(20)
        return
    sys.stdout.write(reply)
    if mode == "fail":
        sys.exit(7)


if __name__ == "__main__":
    main()
