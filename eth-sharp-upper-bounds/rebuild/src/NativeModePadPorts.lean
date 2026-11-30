import Paper7.NativeDfsPortWords
import NeutralWidthDegree

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsNetwork.PortWords NativePhysicalSlots

def appended {E V : Nat} (f : Fin E→Fin V) (P : Nat) :
    Fin (E+P)→Fin (V+P) :=
  Fin.addCases (fun i=>Fin.castAdd P (f i)) (fun j=>Fin.natAdd V j)

theorem old_port_order {E V P : Nat} (f : Fin E→Fin V) (v : Fin V)
    (bits : Fin (E+P)→Bool) :
    word (appended f P) (Fin.castAdd P v) bits =
      word f v (fun i=>bits (Fin.castAdd P i)) := by
  let lift_ (e : {i : Fin E // f i=v}) : {b : Fin (E+P) // appended f P b=Fin.castAdd P v} :=
    ⟨Fin.castAdd P e.val,by
      unfold appended
      rw [Fin.addCases_left,e.property]⟩
  have k : StrictMono lift_ := by
    intro i j h
    exact h
  have onto : Function.Surjective lift_ := by
    rintro ⟨u,hu⟩
    revert hu
    refine Fin.addCases (fun i=>?_) (fun j=>?_) u
    · intro h
      have v_ : f i=v := by
        have aa : Fin.castAdd P (f i)=Fin.castAdd P v := by
          simpa only [appended,Fin.addCases_left] using h
        exact Fin.ext (congrArg (fun t : Fin (V+P)=>t.val) aa)
      exact ⟨⟨i,v_⟩,rfl⟩
    · intro h
      have nn : Fin.natAdd V j=Fin.castAdd P v := by
        simpa only [appended,Fin.addCases_right] using h
      have w := congrArg Fin.val nn
      change V+j.val=v.val at w
      omega
  rw [transport f v (appended f P) (Fin.castAdd P v) lift_ k onto]
  unfold word
  rw [List.ofFn_eq_map]
  conv_rhs => rw [← List.finRange_map_get (slots (incidents f v)), List.map_map]
  rfl

/-- Every padded port is exactly the one measured fresh wire, while
all original vertex port orders are left unchanged. -/
theorem fresh_port_order {E V P : Nat} (f : Fin E→Fin V) (p : Fin P)
    (bits : Fin (E+P)→Bool) :
    word (appended f P) (Fin.natAdd V p) bits=[bits (Fin.natAdd E p)] := by
  let z : Fin 1→Fin 1 := fun _=>0
  let m (_ : {i : Fin 1 // z i=0}) :
      {b : Fin (E+P) // appended f P b=Fin.natAdd V p} :=
    ⟨Fin.natAdd E p,by simp [appended]⟩
  have sm : StrictMono m := by
    intro a b h
    have e : a=b := Subsingleton.elim _ _
    subst b
    exact False.elim (lt_irrefl _ h)
  have onto : Function.Surjective m := by
    rintro ⟨u,ok⟩
    revert ok
    refine Fin.addCases (fun i=>?_) (fun j=>?_) u
    · intro h
      have nn : Fin.castAdd P (f i)=Fin.natAdd V p := by
        simpa only [appended,Fin.addCases_left] using h
      have w := congrArg Fin.val nn
      change (f i).val=V+p.val at w
      have z := (f i).isLt
      omega
    · intro h
      have nn : Fin.natAdd V j=Fin.natAdd V p := by
        simpa only [appended,Fin.addCases_right] using h
      have w := congrArg Fin.val nn
      change V+j.val=V+p.val at w
      have a : j=p := Fin.ext (by omega)
      subst j
      exact ⟨⟨0,rfl⟩,rfl⟩
  rw [transport z 0 (appended f P) (Fin.natAdd V p) m sm onto]
  rfl

#print axioms old_port_order
#print axioms fresh_port_order
end SharpETH.Compact.NeutralPadding
