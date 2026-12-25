#!/usr/bin/env python3
"""Entry point for the tworow_k2_k8 clean-room C certificate replay."""
import sys
from replay_cert import main

if __name__ == "__main__":
    sys.exit(main(["-m", "tworow_k2_k8", *sys.argv[1:]]))
