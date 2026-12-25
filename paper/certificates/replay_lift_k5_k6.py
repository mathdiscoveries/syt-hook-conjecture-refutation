#!/usr/bin/env python3
"""Entry point for the lift_k5_k6 clean-room C certificate replay."""
import sys
from replay_cert import main

if __name__ == "__main__":
    sys.exit(main(["-m", "lift_k5_k6", *sys.argv[1:]]))
