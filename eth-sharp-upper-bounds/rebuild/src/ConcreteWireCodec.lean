import SharpFixedConcretePack
import PhysicalWordEquality
import Mathlib.Data.List.Dedup

namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files
open SharpETH.Fixed.Concrete
open Paper7.CircuitLanguages
local instance : BEq Word := instBEqOfDecidableEq
local instance {n : Nat} (F : Formula (Fin n)) : BEq F := instBEqOfDecidableEq

theorem pair_tensor_injective (a b c d : Word) (h : pair a b=pair c d) :
    a=c ∧ b=d := by
  obtain ⟨D,o,f,A,e,clk,p⟩ := fst_ (fun i : Word×Word=>i.1) (fun i=>i.2)
  obtain ⟨Q,z,g,B,j,ck,q⟩ := snd_ (fun i : Word×Word=>i.1) (fun i=>i.2)
  have h1 (F : ReductionLanguages.Input → ReductionLanguages.Input) :
      F (Fields.word (pair a b))=F (Fields.word (pair c d)) := by rw [h]
  have u := h1 f
  have v := h1 g

  constructor
  · have x := p (a,b)
    have y := p (c,d)
    change f (Fields.word (pair a b))=Fields.word a at x
    change f (Fields.word (pair c d))=Fields.word c at y
    rw [x,y] at u
    simpa only [Fields.bits_word] using congrArg Fields.bits u
  · have x := q (a,b)
    have y := q (c,d)
    change g (Fields.word (pair a b))=Fields.word b at x
    change g (Fields.word (pair c d))=Fields.word d at y
    rw [x,y] at v
    simpa only [Fields.bits_word] using congrArg Fields.bits v

def fixedWireCode {n : Nat} {F : Formula (Fin n)} (cs : List F) (w : Wire F) : Word :=
  match w with
  | .inl f => false :: pair (tally (cs.idxOf f.1)) (tally f.2.val.val)
  | .inr f => true :: pair (tally f.1.val) (tally f.2.val)

theorem actual_wire_codec_injective {n : Nat} {F : Formula (Fin n)}
    (cs : List F) (hc : ∀ C, C∈cs) :
    Function.Injective (fixedWireCode cs) := by
  intro a b h
  rcases a with a|a <;> rcases b with b|b <;> simp only [fixedWireCode,List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and] at h
  · obtain ⟨hc',hv⟩ := pair_tensor_injective _ _ _ _ h
    have eqClause : cs.idxOf a.1=cs.idxOf b.1 := by
      simpa [tally] using congrArg List.length hc'
    have eqVar : a.2.val.val=b.2.val.val := by
      simpa [tally] using congrArg List.length hv
    have c1 : cs.idxOf a.1 <cs.length := List.idxOf_lt_length_iff.mpr (hc a.1)
    have c2 : cs.idxOf b.1 <cs.length := List.idxOf_lt_length_iff.mpr (hc b.1)
    have ap := List.idxOf_get (a:=a.1) (l:=cs) c1
    have bp := List.idxOf_get (a:=b.1) (l:=cs) c2
    have Ecl : a.1=b.1 := by
      rw [←ap,←bp]
      congr 1
      exact Fin.ext eqClause
    cases a with
    | mk acl arv =>
      cases b with
      | mk bcl brv =>
        change acl=bcl at Ecl
        subst bcl
        exact congrArg Sum.inl (congrArg (Sigma.mk acl) (Subtype.ext (Fin.ext eqVar)))
  · obtain ⟨hv,hj⟩ := pair_tensor_injective _ _ _ _ h
    have e1 : a.1=b.1 := Fin.ext (by simpa [tally] using congrArg List.length hv)
    have e2 : a.2.val=b.2.val := by simpa [tally] using congrArg List.length hj
    cases a with
    | mk av aj =>
      cases b with
      | mk bv bj =>
        change av=bv at e1
        subst bv
        exact congrArg Sum.inr (congrArg (Sigma.mk av) (Fin.ext e2))

theorem coded_inventory_exact {n : Nat} {F : Formula (Fin n)}
    (cs : List F) (hc : ∀ C, C∈cs) :
    (((emittedRows cs).flatten).map (fixedWireCode cs)).dedup =
      (inventory cs).map (fixedWireCode cs) :=
  List.dedup_map_of_injective (actual_wire_codec_injective cs hc) _

theorem coded_ordinal_exact {n : Nat} {F : Formula (Fin n)}
    (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs) (w : Wire F) :
    ((inventory cs).map (fixedWireCode cs)).idxOf (fixedWireCode cs w) =
      (orderedId cs hd hc w).val := by
  let j := orderedId cs hd hc w
  have good : (inventory cs).get j=w :=
    (List.Nodup.getEquivOfForallMemList _ (List.nodup_dedup _) (inventory_has cs hd hc)).apply_symm_apply w
  have h : j.val < ((inventory cs).map (fixedWireCode cs)).length := by
    simpa only [List.length_map] using j.isLt
  have agree : ((inventory cs).map (fixedWireCode cs)).get ⟨j.val,h⟩=fixedWireCode cs w := by
    rw [List.get_eq_getElem,List.getElem_map]
    exact congrArg (fixedWireCode cs) good
  have dk := (List.nodup_dedup ((emittedRows cs).flatten)).map
    (actual_wire_codec_injective cs hc)
  have h0 := List.get_idxOf dk ⟨j.val,h⟩
  change ((inventory cs).map (fixedWireCode cs)).idxOf
    (((inventory cs).map (fixedWireCode cs)).get ⟨j.val,h⟩) = j.val at h0
  simpa only [agree] using h0

#print axioms pair_tensor_injective
#print axioms actual_wire_codec_injective
#print axioms coded_inventory_exact
#print axioms coded_ordinal_exact
end
end SharpETH.Fixed.Producer

