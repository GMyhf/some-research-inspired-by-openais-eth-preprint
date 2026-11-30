import Paper7.NativeArithmeticHandoffControl
import Paper7.CircuitLanguageTapeLayout

/-! Two independent finite machines reuse four named tapes. The
fifth shared slot carries the original input. All other source- and
target-machine tapes occupy disjoint fresh blocks. -/
namespace Paper7.NativeArithmeticFile.Handoff.Layout
open WordSimulation.MultiTape Placement

def lanes (s e : ℕ):=5+(s+e)
def top (s e : ℕ) : Placement.Layout 5 (lanes s e):=.prefix (by unfold lanes;omega)
def common (i : Fin 4) : Fin 5:=Fin.lastCases 4 Handoff.slot i
def shared (s e : ℕ) (i : Fin 4):=(top s e).slot (common i)
def rawLane (s e : ℕ):=(top s e).slot 3
def scannerFresh (e : ℕ) (i : Fin s) : Fin (lanes s e):=Fin.natAdd 5 (i.castAdd e)
def solverFresh (s : ℕ) (i : Fin e) : Fin (lanes s e):=Fin.natAdd 5 (Fin.natAdd s i)

theorem shared_val (s e : ℕ) (i : Fin 4) : (shared s e i).val=(common i).val:=rfl
theorem shared_injective (s e : ℕ) : Function.Injective (shared s e):=by
  intro i j eq
  have h:=congrArg Fin.val eq
  simp only [shared_val] at h
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

def sourceSlot (ports : Placement.Layout 4 s) (e : ℕ) (i : Fin s) : Fin (lanes s e):=
  match ports.lookup i with | some p=>shared s e p | none=>scannerFresh e i
def targetSlot (ports : Placement.Layout 4 e) (s : ℕ) (i : Fin e) : Fin (lanes s e):=
  match ports.lookup i with | some p=>shared s e p | none=>solverFresh s i

theorem source_injective (ports : Placement.Layout 4 s) (e : ℕ) : Function.Injective (sourceSlot ports e):=by
  intro i j eq
  cases a:ports.lookup i with
  | none=>
    cases b:ports.lookup j with
    | none=>apply Fin.ext;have h:=congrArg Fin.val eq;simp [sourceSlot,a,b,scannerFresh] at h;exact h
    | some t=>have h:=congrArg Fin.val eq;simp only [sourceSlot,a,b,scannerFresh,Fin.coe_natAdd,Fin.coe_castAdd,shared_val] at h;have:= (common t).isLt;omega
  | some p=>
    cases b:ports.lookup j with
    | none=>have h:=congrArg Fin.val eq;simp only [sourceSlot,a,b,scannerFresh,Fin.coe_natAdd,Fin.coe_castAdd,shared_val] at h;have:=(common p).isLt;omega
    | some q=>simp only [sourceSlot,a,b] at eq;have same:=shared_injective s e eq;exact (ports.slot_lookup i p a).symm.trans (same ▸ ports.slot_lookup j q b)

theorem target_injective (ports : Placement.Layout 4 e) (s : ℕ) : Function.Injective (targetSlot ports s):=by
  intro i j eq
  cases a:ports.lookup i with
  | none=>
    cases b:ports.lookup j with
    | none=>apply Fin.ext;have h:=congrArg Fin.val eq;simp [targetSlot,a,b,solverFresh] at h;exact h
    | some t=>have h:=congrArg Fin.val eq;simp only [targetSlot,a,b,solverFresh,Fin.coe_natAdd,shared_val] at h;have:=(common t).isLt;omega
  | some p=>
    cases b:ports.lookup j with
    | none=>have h:=congrArg Fin.val eq;simp only [targetSlot,a,b,solverFresh,Fin.coe_natAdd,shared_val] at h;have:=(common p).isLt;omega
    | some q=>simp only [targetSlot,a,b] at eq;have same:=shared_injective s e eq;exact (ports.slot_lookup i p a).symm.trans (same ▸ ports.slot_lookup j q b)

def source (ports : Placement.Layout 4 s) (e : ℕ) : Placement.Layout s (lanes s e):=CircuitLanguages.Preparation.injectLayout _ (source_injective ports e)
def target (ports : Placement.Layout 4 e) (s : ℕ) : Placement.Layout e (lanes s e):=CircuitLanguages.Preparation.injectLayout _ (target_injective ports s)

theorem source_at (ports : Placement.Layout 4 s) (e : ℕ) (p : Fin 4) : (source ports e).slot (ports.slot p)=shared s e p:=by
  change sourceSlot ports e _=_;rw [sourceSlot,ports.lookup_slot]
theorem target_at (ports : Placement.Layout 4 e) (s : ℕ) (p : Fin 4) : (target ports s).slot (ports.slot p)=shared s e p:=by
  change targetSlot ports s _=_;rw [targetSlot,ports.lookup_slot]
theorem absent (ports : Placement.Layout a b) (j : Fin b) (no : ∀i,ports.slot i≠j) : ports.lookup j=none:=by
  cases h:ports.lookup j with | none=>rfl | some i=>exact (no i (ports.slot_lookup j i h)).elim
theorem common_ne_raw (p : Fin 4) : common p≠3:=by fin_cases p <;> decide
theorem raw_empty (ports : Placement.Layout 4 s) (e : ℕ) : (source ports e).lookup (rawLane s e)=none:=by
  apply absent;intro i eq
  change sourceSlot ports e i=_ at eq
  cases h:ports.lookup i with
  | some p=>rw [sourceSlot,h] at eq;exact common_ne_raw p ((top s e).injective eq)
  | none=>have k:=congrArg Fin.val eq;rw [sourceSlot,h] at k;change 5+i.val=3 at k;omega
theorem unused_target (ports : Placement.Layout 4 s) (j : Fin e) : (source ports e).lookup (solverFresh s j)=none:=by
  apply absent;intro i eq
  change sourceSlot ports e i=_ at eq
  cases h:ports.lookup i with
  | some p=>have k:=congrArg Fin.val eq;rw [sourceSlot,h,shared_val] at k;change (common p).val=5+(s+j.val) at k;have:=(common p).isLt;omega
  | none=>have k:=congrArg Fin.val eq;rw [sourceSlot,h] at k;change 5+i.val=5+(s+j.val) at k;have:=i.isLt;omega
theorem fresh_off (s : ℕ) (j : Fin e) : (top s e).lookup (solverFresh s j)=none:=by
  simp [top,Placement.Layout.prefix,solverFresh]

end Paper7.NativeArithmeticFile.Handoff.Layout
#print axioms Paper7.NativeArithmeticFile.Handoff.Layout.unused_target
