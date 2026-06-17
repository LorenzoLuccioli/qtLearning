import Formalization.qt.Narayana

open Narayana

namespace Polyomino

/-- The `area` and `bounce` statistics on `Polyomino` are a Narayana pair. -/
theorem area_bounce_pair (m n : ℕ) : pair m n (area (m := m) (n := n)) bounce := by
  simp [pair, EquallyDistributed₂]

end Polyomino
