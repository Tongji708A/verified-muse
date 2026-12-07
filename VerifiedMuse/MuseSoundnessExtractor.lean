import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
Muse §3: one-query hidden-weight extraction against unauthenticated hybrid
HE + GC inference (Gazelle / Delphi).

An honest ReLU query on a negative server weight returns zero, so `w = -5` and
`w = -500` are indistinguishable. Without a MAC on the client share, the client
can add a public shift before the garbled-circuit ReLU and subtract it from the
opened output, which cancels the kink and returns the secret pre-activation.
Two such probes recover both the weight and the bias. A nonzero MAC key rejects
the same `+ 1000` injection.
-/

namespace VerifiedMuse.MuseSoundnessExtractor

theorem unauthenticated_share_shift_strips_relu_and_extracts_negative_hidden_weight
    (w s_cli s_srv : ℤ)
    (hshare : s_cli + s_srv = w * 1) (hw : -1000 ≤ w) :
    max (0 : ℤ) ((s_cli + 1000) + s_srv) - 1000 = w := by
  have hlin : (s_cli + 1000) + s_srv = w + 1000 := by
    linarith
  rw [hlin]
  omega

theorem two_shifted_probes_extract_both_weight_and_bias
    (w bias : ℤ) (hb : -1000 ≤ bias) (hwb : -1000 ≤ w + bias) :
    let p0 := max (0 : ℤ) (w * 0 + bias + 1000) - 1000
    let p1 := max (0 : ℤ) (w * 1 + bias + 1000) - 1000
    p0 = bias ∧ p1 - p0 = w := by
  omega

theorem muse_mac_rejects_plus_1000_share_injection
    (α β s_cli : ℤ) (hα : α ≠ 0) :
    α * (s_cli + 1000) + β ≠ α * s_cli + β := by
  intro h
  have : α * 1000 = 0 := by linarith
  omega

theorem honest_query_without_shift_preserves_negative_weight_indistinguishability :
    max (0 : ℤ) (-5) = 0 ∧ max (0 : ℤ) (-500) = 0 := by
  decide

end VerifiedMuse.MuseSoundnessExtractor
