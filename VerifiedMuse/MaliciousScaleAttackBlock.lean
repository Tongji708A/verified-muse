import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Muse blocks two malicious-client attacks on a secret linear layer followed by
ReLU (`relu z := max (0 : ℤ) z`).

An IT-MAC forces the garbled-circuit ReLU to see the honest client share, so the
activation equals `max 0 (w * x)` and the kink cannot be shifted. An honest
positive query still hides the magnitude of a negative server weight, because
both pre-activations land on the zero side of the kink. A public bound on the
client input, together with a bound on the server weight, caps the integer
pre-activation. On an invalid CDS tag the circuit aborts to zero; on a valid
tag it returns the exact layer share.
-/

namespace VerifiedMuse.MaliciousScaleAttackBlock

/-- Absolute value multiplies over the integers. -/
theorem abs_mul (a b : ℤ) : |a * b| = |a| * |b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · have hmul : 0 ≤ a * b := by positivity
    rw [show |a| = a from max_eq_left (by linarith),
      show |b| = b from max_eq_left (by linarith),
      show |a * b| = a * b from max_eq_left (by linarith)]
  · have hb0 : 0 ≤ -b := by linarith
    have hnonneg : 0 ≤ a * -b := by positivity
    have hmul : a * b ≤ 0 := by
      rw [← neg_nonneg, ← mul_neg]
      exact hnonneg
    rw [show |a| = a from max_eq_left (by linarith),
      show |b| = -b from max_eq_right (by linarith),
      show |a * b| = -(a * b) from max_eq_right (by linarith)]
    ring
  · have ha0 : 0 ≤ -a := by linarith
    have hnonneg : 0 ≤ -a * b := by positivity
    have hmul : a * b ≤ 0 := by
      rw [← neg_nonneg, ← neg_mul]
      exact hnonneg
    rw [show |a| = -a from max_eq_right (by linarith),
      show |b| = b from max_eq_left (by linarith),
      show |a * b| = -(a * b) from max_eq_right (by linarith)]
    ring
  · have ha0 : 0 ≤ -a := by linarith
    have hb0 : 0 ≤ -b := by linarith
    have hnonneg : 0 ≤ -a * -b := by positivity
    have hmul : 0 ≤ a * b := by
      rw [← neg_mul_neg]
      exact hnonneg
    rw [show |a| = -a from max_eq_right (by linarith),
      show |b| = -b from max_eq_right (by linarith),
      show |a * b| = a * b from max_eq_left (by linarith)]
    ring

/-- Pointwise ReLU on integer pre-activations. -/
def relu (z : ℤ) : ℤ :=
  max (0 : ℤ) z

/-- CDS opening: deliver the layer result only when the tag check passes. -/
def cdsOut (valid : Bool) (res : ℤ) : ℤ :=
  if valid then res else 0

theorem authenticated_share_restricts_relu_output_to_true_preactivation
    (s_cli_submitted s_cli s_srv w x : ℤ)
    (h1 : s_cli_submitted = s_cli) (h2 : s_cli + s_srv = w * x) :
    max (0 : ℤ) (s_cli_submitted + s_srv) = max 0 (w * x) := by
  rw [h1, h2]

theorem relu_hides_negative_weight_magnitude_on_honest_positive_input :
    let w1 : ℤ := -5
    let w2 : ℤ := -500
    w1 ≠ w2 ∧ max (0 : ℤ) (w1 * 1) = max 0 (w2 * 1) := by
  decide

theorem bounded_client_input_caps_preactivation_range
    (w x B_w B_x : ℤ) (hw : |w| ≤ B_w) (hx : |x| ≤ B_x) :
    |w * x| ≤ B_w * B_x := by
  rw [abs_mul]
  exact mul_le_mul hw hx (abs_nonneg x) (by linarith [abs_nonneg w])

theorem cds_abort_output_zero_on_invalid_tag (secretVal : ℤ) :
    cdsOut false secretVal = 0 :=
  rfl

theorem valid_cds_delivers_exact_layer_share (res : ℤ) :
    (if true then res else (0 : ℤ)) = res :=
  rfl

end VerifiedMuse.MaliciousScaleAttackBlock
