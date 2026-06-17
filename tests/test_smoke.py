import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import mapseek.symbolic as symbolic
from mapseek.common.build_qt_narayana import build_qt_narayana_payload
from mapseek.common.datasets import build_skip_pairing_dataset_payload
from mapseek.common.formats import read_formula_file, write_formula_file
from mapseek.common.paths import default_dataset_path, default_qt_path
from mapseek.functional import evaluate_named_statistic, load_functional_dataset
from mapseek.symbolic.generate_logical_formulas import GeneratorConfig, generate_formulas
from mapseek.symbolic.parallel_evaluator import evaluate_formulas, load_dataset


class SmokeTests(unittest.TestCase):
    def test_public_api_imports(self) -> None:
        self.assertTrue(hasattr(symbolic, "generate_formulas"))
        self.assertTrue(hasattr(symbolic, "evaluate_formulas"))
        self.assertTrue(hasattr(symbolic, "run_search"))

    def test_generator_smoke(self) -> None:
        formulas = generate_formulas(
            GeneratorConfig(
                num_formulas=25,
                min_length=5,
                max_length=80,
                depth=3,
                seed=1,
            )
        )
        self.assertEqual(len(formulas), 25)
        self.assertTrue(all("t" not in formula for formula in formulas))
        self.assertTrue(all(formula.endswith("% 3") for formula in formulas))

    def test_jsonl_formula_roundtrip(self) -> None:
        formulas = ["((a = b)) % 3", "((c > d)) % 3"]
        with TemporaryDirectory() as tmpdir:
            path = Path(tmpdir) / "formulas.jsonl"
            write_formula_file(path, formulas)
            self.assertEqual(read_formula_file(path), formulas)

    def test_evaluator_smoke(self) -> None:
        dataset = load_dataset(default_dataset_path())
        formulas = [
            "(((a = b) ∨ (c > c)) - (i + c)) % 3",
            "((i - ((a = 1) ∨ (c < 0)))) % 3",
        ]
        distances = evaluate_formulas(formulas, dataset, num_workers=0)
        self.assertEqual(len(distances), 2)
        self.assertTrue(all(distance >= 0 for distance in distances))

    def test_functional_dataset_and_named_statistic_smoke(self) -> None:
        dataset = load_functional_dataset(default_dataset_path(), validation_ratio=0.05, split_seed=1)
        self.assertEqual(dataset.inputs.shape[0], dataset.candidate_targets.shape[0])
        self.assertEqual(dataset.inputs.shape[1:], (14, 14))

        for name in ("mag", "leap", "skew"):
            result = evaluate_named_statistic(
                default_dataset_path(),
                name,
                validation_ratio=0.05,
                split_seed=1,
            )
            self.assertEqual(result["strict_incorrect_all"], 0)
            self.assertIn("assignments", result)
            self.assertEqual(len(result["assignments"]), dataset.inputs.shape[0])

    def test_dataset_builder_matches_bundled_dataset(self) -> None:
        bundled = Path(default_dataset_path()).read_text(encoding="utf-8")
        self.assertEqual(json.loads(bundled)["k"], 3)
        rebuilt = build_skip_pairing_dataset_payload(14, k=3, refined=True)
        rebuilt_text = json.dumps(rebuilt, indent=2) + "\n"
        self.assertEqual(bundled, rebuilt_text)

    def test_qt_builder_matches_bundled_qt_file(self) -> None:
        bundled = Path(default_qt_path()).read_text(encoding="utf-8")
        self.assertEqual(json.loads(bundled)["k"], 3)
        rebuilt = build_qt_narayana_payload(14, k=3)
        rebuilt_text = json.dumps(rebuilt, indent=2) + "\n"
        self.assertEqual(bundled, rebuilt_text)

    def test_generic_builders_support_nondefault_k(self) -> None:
        with TemporaryDirectory() as tmpdir:
            qt_path = Path(tmpdir) / "qt_narayana_n12_k4.json"
            qt_payload = build_qt_narayana_payload(12, k=4)
            qt_path.write_text(json.dumps(qt_payload, indent=2) + "\n", encoding="utf-8")

            dataset = build_skip_pairing_dataset_payload(12, k=4, refined=True, qt_path=qt_path)
            self.assertEqual(dataset["k"], 4)
            self.assertEqual(dataset["n"], 12)
            self.assertTrue(dataset["families"])
            self.assertEqual(
                dataset["summary"]["total_partitions"],
                sum(int(family["count"]) for family in dataset["families"]),
            )


if __name__ == "__main__":
    unittest.main()
