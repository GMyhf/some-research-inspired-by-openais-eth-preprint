import SharpFlowerNativeEvents
import SharpFlowerCleanBootBudget

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.MainSparse ETHSharpOuter.SparseDfs
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsControl.Files
open CanonicalStreamExact

namespace BareRaw

theorem schedule_valid (x : BareRaw) (k : ℕ) : 2≤x.M k :=
  (ETHSharpOuter.ThinSparse.parameter_test k (ETHSharpOuter.dyadicIndex (ETHSharpOuter.sourceScale x.vars))).1

def root (x : BareRaw) (k : ℕ) (width : widthAtMost (relabelRows x.rows) k) :
    Legal (k:=k) := by
  let boot := x.clean_.boot k
  have names := CleanBoot.source_normalize x k
  have wide : widthAtMost (relabelRows boot.bitmap.rows) k := by
    rw [names]
    exact normalized_width width
  have mini : antichain (relabelRows boot.bitmap.rows) := by
    rw [names]
    exact minimal_antichain _
  exact ⟨x.vars,x.M k,by have t := x.schedule_valid k;omega,x.fuel k,[],⟨x.vars+1,0,0⟩,
    boot.bitmap.rows,(relabel_wide_iff _).mp wide,(relabel_antichain_iff _).mp mini⟩

theorem root_form (x : BareRaw) (k : ℕ) (w : widthAtMost (relabelRows x.rows) k) :
    (x.root k w).form=normalize (relabelRows x.rows) := CleanBoot.source_normalize x k

theorem root_clean (x : BareRaw) (k : ℕ) (w : widthAtMost (relabelRows x.rows) k) :
    clean (x.root k w).form := by
  rw [x.root_form k w]
  exact normalized_clean _

theorem root_native_tree (x : BareRaw) (k : ℕ) (w : widthAtMost (relabelRows x.rows) k) :
    ∃ T, NativeTree (x.root k w) T := by
  let y:=x.root k w
  have yform := x.root_form k w
  have clean := x.root_clean k w
  have anti : antichain y.form := by rw [yform]; exact minimal_antichain _
  have ywide : widthAtMost y.form k := by rw [yform]; exact normalized_width w
  apply y.reachable_native_tree y.form anti clean ywide clean (x.schedule_valid k)
    Paper7.MainUniform.SparseOrder.Walk.start
  simp only [List.length_nil,Nat.zero_add]
  rfl

theorem root_output_word (x : BareRaw) (k : ℕ) (w : widthAtMost (relabelRows x.rows) k)
    (T : Paper7.MainSparse.Tree (Fin x.vars)) :
    (x.clean_.boot k).end_ = RuntimeNode.file (x.root k w).header (x.vars+1)
      ([((x.root k w).frame,T)],0) := rfl

#print axioms root_native_tree
#print axioms root_output_word
end BareRaw
end ETHSharpOuter.SparseDfs.Flower
