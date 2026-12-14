import importlib.util
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "tools" / "verify_g29_box.py"


class EffectiveBoxControls(unittest.TestCase):
    def test_optimization_is_rejected(self):
        result = subprocess.run(
            [sys.executable, "-O", str(SCRIPT)],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("without -O", result.stderr)

    @unittest.skipUnless(importlib.util.find_spec("numpy"), "NumPy is required")
    def test_changed_ordered_correspondence_is_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            data_dir = Path(temporary)
            for name in ("congruences.txt", "rational_dual.txt"):
                shutil.copyfile(ROOT / "data" / "g29" / name, data_dir / name)
            path = data_dir / "congruences.txt"
            content = path.read_text()
            self.assertIn("cong0 [0] = [1]", content)
            path.write_text(content.replace("cong0 [0] = [1]", "cong0 [1] = [0]", 1))
            result = subprocess.run(
                [sys.executable, "-B", str(SCRIPT), "--data-dir", str(data_dir)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("unexpected public input hash", result.stderr)


if __name__ == "__main__":
    unittest.main()
