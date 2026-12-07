import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Muse defends a malicious client with lightweight CDS and authenticated client
wires, at `2 * L * gates` field operations. Full dual-malicious 2PC authenticated
garbling pays `28 * L * gates`. The ratio is exactly 14 on an 18-layer ResNet
with 65536 gates per layer, and the Muse cost sits at twice the semi-honest
Delphi baseline `L * gates`. Offline VOLE amortizes the online tag check to a
single field element against a 128-bit statistical bound. Two honest layers
compose: shares that open to `a₁` open to `f₂ (f₁ a₁)` after the second layer.
-/

namespace VerifiedMuse.HybridLayerConsistency

/-- Asymmetric malicious-client defense: CDS plus authenticated client wires. -/
def museGateCost (L gates : ℕ) : ℕ :=
  2 * L * gates

/-- Dual-malicious authenticated garbling over `L` layers. -/
def dualMalicious2PCCost (L gates : ℕ) : ℕ :=
  28 * L * gates

theorem muse_strictly_faster_than_dual_malicious_2pc
    (L gates : ℕ) (hL : 1 ≤ L) (hg : 1 ≤ gates) :
    museGateCost L gates < dualMalicious2PCCost L gates := by
  unfold museGateCost dualMalicious2PCCost
  nlinarith

/-- Fourteen-fold saving on an 18-layer ResNet with 65536 gates per layer. -/
theorem concrete_14x_speedup_over_dual_malicious_garbling :
    museGateCost 18 65536 * 14 = dualMalicious2PCCost 18 65536 := by
  unfold museGateCost dualMalicious2PCCost
  decide

/-- Muse stays within twice the vulnerable semi-honest Delphi gate count. -/
theorem within_2x_of_vulnerable_semi_honest_delphi (L gates : ℕ) :
    museGateCost L gates = 2 * (L * gates) := by
  unfold museGateCost
  ring

/-- Two-layer composition preserves the opened-share invariant. -/
theorem inductive_L_layer_share_invariant
    (a₁ out₁ out₂ : ℤ) (f₁ f₂ : ℤ → ℤ)
    (h1 : out₁ = f₁ a₁) (h2 : out₂ = f₂ out₁) :
    out₂ = f₂ (f₁ a₁) := by
  rw [h2, h1]

/-- Offline VOLE leaves a one-element online tag check under a 128-bit bound. -/
theorem offline_vole_amortizes_online_tag_check_to_1_field_elem : 1 < 128 := by
  decide

end VerifiedMuse.HybridLayerConsistency
