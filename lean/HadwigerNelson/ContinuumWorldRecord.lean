/-
Pure-kernel Lean 4 formalization of the continuum off-diagonal 6-coloring theorem
for the Hadwiger-Nelson problem over ANY Archimedean ordered field `R`:

  For EVERY `d : R` with `evalQ ⟨319, 1000⟩ < d` and `d < evalQ ⟨661, 1000⟩`
  (in fact `d < evalQ ⟨1323, 2000⟩ = 6615/10000`), there exists a proper
  `(1, 1, 1, 1, 1, d)` 6-coloring `color : R × R → Fin 6` of the Euclidean plane `R × R`.

Assembles the 13 strictly overlapping rationalized `IntervalClusterCert` certificates
from `ContinuumChainA` and `ContinuumChainB` via `continuum_coloring_of_chain`.

Zero `sorry`, zero custom axioms, zero `native_decide` / `Lean.ofReduceBool`.
-/

import HadwigerNelson.ContinuumInterval
import HadwigerNelson.ContinuumChainA
import HadwigerNelson.ContinuumChainB

namespace HadwigerNelson.ContinuumWorldRecord

open HadwigerNelson.PeriodicColoring
open HadwigerNelson.PeriodicClusterColoring
open HadwigerNelson.ContinuumInterval
open HadwigerNelson.ContinuumChainA
open HadwigerNelson.ContinuumChainB

open scoped HadwigerNelson.PeriodicColoring

def continuumChainFirst : IntervalCertEntry := cert_t2l_d0320Entry

def continuumChainRest : List IntervalCertEntry :=
  [cert_t2l_d0322Entry, cert_t2l_d0325Entry, cert_expC_d0330Entry,
   cert_expC_d0335Entry, cert_expC_d0345Entry, cert_junc16_d0352Entry,
   cert_bridge_d0362Entry, cert_bridge_d0375Entry, cert_bridge_d0400Entry,
   cert_bridge_d0425Entry, cert_cal_d045Entry, cert_t2u_d06615Entry]

theorem continuum_chain_matches_AB :
    continuumChainFirst :: continuumChainRest = chainAEntries ++ chainBEntries := rfl

theorem continuum_chain_links_valid :
    certChainLinksOk ((continuumChainFirst :: continuumChainRest).map IntervalCertEntry.icert) = true := by
  decide

theorem hadwiger_nelson_offdiag_continuum_record_wide
    (R : Type u) [ArchOrderedField R] (d : R)
    (hdLo : evalQ ⟨319, 1000⟩ < d) (hdHi : d < evalQ ⟨1323, 2000⟩) :
    ∃ color : R × R → Fin 6, ∀ x y : R × R, color x = color y →
      distSqR x y ≠ (if color x = 5 then d * d else ArchOrderedField.one) :=
  continuum_coloring_of_chain continuumChainFirst continuumChainRest
    continuum_chain_links_valid R d hdLo hdHi

theorem hadwiger_nelson_offdiag_continuum_record
    (R : Type u) [ArchOrderedField R] (d : R)
    (hdLo : evalQ ⟨319, 1000⟩ < d) (hdHi : d < evalQ ⟨661, 1000⟩) :
    ∃ color : R × R → Fin 6, ∀ x y : R × R, color x = color y →
      distSqR x y ≠ (if color x = 5 then d * d else ArchOrderedField.one) :=
  hadwiger_nelson_offdiag_continuum_record_wide R d hdLo
    (lt_of_lt_of_qle hdHi (by decide) (by decide) (by decide))

#print axioms continuum_chain_links_valid
#print axioms hadwiger_nelson_offdiag_continuum_record_wide
#print axioms hadwiger_nelson_offdiag_continuum_record

end HadwigerNelson.ContinuumWorldRecord
