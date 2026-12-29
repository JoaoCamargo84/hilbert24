"""Puts scripts/classical_propositional/ on the import path, so that the lab can use hughes_cut, check_g8h, check_g8k and check_g12."""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
