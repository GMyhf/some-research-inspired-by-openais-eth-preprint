import AllRaggedRows
import ConcreteWireCodec

/-! Exact byte-order correspondence between the normalized ragged row
scanner and the frozen typed emittedRows. The normalized clause order is
not replaced by a permutation or cardinality-only statement. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files
open SharpETH.Fixed.Concrete
local instance {n : Nat} (F : Formula (Fin n)) : BEq F := instBEqOfDecidableEq

def ScopeMatch (p : LegalClauseBank) {F : Formula (Fin p.n)} (cs : List F)
    (size : p.rows.length=cs.length) : Prop :=
  ∀ (i : Fin p.rows.length) (j : Fin p.n),
    (∃ x∈p.rows.get i,x/2=j.val) ↔ j∈scope (cs.get (Fin.cast size i)).val

theorem clause_codec_exact (p : LegalClauseBank) {F : Formula (Fin p.n)} (cs : List F)
    (size : p.rows.length=cs.length) (hd : cs.Nodup) (rel : ScopeMatch p cs size)
    (i : Fin p.rows.length) :
    (p.address i).a.keys = (clauseWires (cs.get (Fin.cast size i))).map (fixedWireCode cs) := by
  classical
  let C := cs.get (Fin.cast size i)
  have ci : cs.idxOf C=i.val := List.get_idxOf hd _
  change _=(clauseWires C).map _
  unfold ExternalClause.keys
  change ((List.range p.n).filter (fun v=>decide (∃ x∈p.rows.get i,x/2=v))).map
    (externalKey i.val) = _
  rw [←List.map_coe_finRange p.n,List.filter_map,List.map_map]
  have filter :
      (List.finRange p.n).filter (fun j=>decide (∃ x∈p.rows.get i,x/2=j.val)) =
        variableOrder C.val := by
    unfold variableOrder
    apply List.filter_congr
    intro j _
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using rel i j
  change (((List.finRange p.n).filter (fun j=>decide (∃ x∈p.rows.get i,x/2=j.val))).map
    (fun j=>externalKey i.val j.val)) = _
  rw [filter]
  unfold clauseWires
  rw [List.map_map]
  change (variableOrder C.val).map (fun v=>externalKey i.val v.val) =
    (variableOrder C.val).attach.map (fun v=>externalKey (cs.idxOf C) v.val.val)
  rw [ci]
  exact (List.attach_map_val (f:=fun j : Fin p.n=>externalKey i.val j.val)).symm

theorem external_codec_exact (p : LegalClauseBank) {F : Formula (Fin p.n)} (cs : List F)
    (size : p.rows.length=cs.length) (hd : cs.Nodup) (rel : ScopeMatch p cs size)
    (v : Fin p.n) :
    (VariableAddress.mk p v).prefix_.external = (scanExternal F v cs).map (fixedWireCode cs) := by
  classical
  let r := (VariableAddress.mk p v).prefix_
  change r.external=_
  unfold VariablePrefix.external VariablePrefix.owners
  change ((List.range p.rows.length).filter (fun j=>!(r.answerAt j).isEmpty)).map
      (fun j=>externalKey j v.val)=_
  rw [←List.map_coe_finRange p.rows.length,List.filter_map,List.map_map]
  change ((List.finRange p.rows.length).filter (fun j=>!(r.answerAt j.val).isEmpty)).map
        (fun j=>externalKey j.val v.val) = _
  rw [←List.filterMap_eq_filter,List.map_filterMap]
  unfold scanExternal scanCopies
  rw [List.map_map,List.map_filterMap]
  have allCs : (List.finRange p.rows.length).map (fun j=>cs.get (Fin.cast size j))=cs := by
    apply List.ext_getElem
    · simp [size]
    · intro j hj hk
      simp [List.get_eq_getElem]
  conv_rhs => rw [←allCs,List.filterMap_map]
  apply List.filterMap_congr
  intro j _
  let C := cs.get (Fin.cast size j)
  have ci : cs.idxOf C=j.val := List.get_idxOf hd _
  have jlt : j.val<p.rows.length := j.isLt
  have flags : (!(r.answerAt j.val).isEmpty) = decide (v∈scope C.val) := by
    change (!(if jlt' : j.val<p.rows.length then
      if ∃ x∈p.rows.get ⟨j.val,jlt'⟩,x/2=v.val then [true] else [] else []).isEmpty) = _
    rw [dif_pos jlt]
    by_cases hm : v∈scope C.val
    · rw [if_pos ((rel j v).mpr hm),decide_eq_true hm]
      rfl
    · rw [if_neg (fun o=>hm ((rel j v).mp o)),decide_eq_false hm]
      rfl
  change (Option.guard (fun j : Fin p.rows.length=> !(r.answerAt j.val).isEmpty) j).map
      (fun j=>externalKey j.val v.val) =
    (scanOne F v C).map (fun pc=>fixedWireCode
      ((List.finRange p.rows.length).map (fun j=>cs.get (Fin.cast size j))) (.inl pc.val))
  rw [allCs]
  unfold Option.guard scanOne
  change (if (!(r.answerAt j.val).isEmpty)=true then some j else none).map
      (fun j=>externalKey j.val v.val) = _
  rw [flags]
  by_cases hm : v∈scope C.val
  · simp only [decide_eq_true hm,if_true,dif_pos hm,Option.map_some]
    change some (externalKey j.val v.val)=some (externalKey (cs.idxOf C) v.val)
    rw [ci]
  · simp only [decide_eq_false hm,Bool.false_eq_true,if_false,dif_neg hm,Option.map_none]

theorem chainScopes_map {A B : Type} (f : A → B) (ext todo : List A) :
    chainScopes (ext.map f) (todo.map f) = (chainScopes ext todo).map (List.map f) := by
  induction todo generalizing ext with
  | nil => simp [chainScopes]
  | cons t ts ih =>
    cases ext with
    | nil => simp [chainScopes]
    | cons a as =>
      cases as with
      | nil => simp [chainScopes]
      | cons b bs =>
        simp only [List.map_cons,chainScopes]
        rw [←List.map_cons,ih]
        rfl

theorem internal_codec_exact (p : LegalClauseBank) {F : Formula (Fin p.n)} (cs : List F)
    (size : p.rows.length=cs.length) (hd : cs.Nodup) (hc : ∀ C, C∈cs)
    (rel : ScopeMatch p cs size) (v : Fin p.n) :
    (VariableAddress.mk p v).linkData.linkBank = (internalList F v).map (fixedWireCode cs) := by
  have ext := congrArg List.length (external_codec_exact p cs size hd rel v)
  rw [List.length_map] at ext
  have sz : (scanExternal F v cs).length = Fintype.card (Copies F v) := by
    simp only [scanExternal,List.length_map,scanCopies_card hd hc]
  have cap : ((VariableAddress.mk p v).prefix_.external).length-3 = LinkCount F v := by
    rw [ext,sz]
  unfold VariableAddress.linkData ChainBankData.linkBank ChainBankData.links
  change (List.range (((VariableAddress.mk p v).prefix_.external).length-3)).map (internalWireKey v.val) = _
  rw [cap,←List.map_coe_finRange,List.map_map]
  simp only [internalList,List.map_ofFn,List.finRange,Function.comp_def]
  rfl

theorem all_coded_rows_exact (p : LegalClauseBank) {F : Formula (Fin p.n)} (cs : List F)
    (size : p.rows.length=cs.length) (hd : cs.Nodup) (hc : ∀ C, C∈cs)
    (rel : ScopeMatch p cs size) :
    p.allRows = (emittedRows cs).map (List.map (fixedWireCode cs)) := by
  unfold LegalClauseBank.allRows emittedRows
  rw [List.map_append]
  congr 1
  · unfold LegalClauseBank.clauseRows
    have step : (fun j : Fin p.rows.length=>(p.address j).a.keys) =
      (fun j=>(clauseWires (cs.get (Fin.cast size j))).map (fixedWireCode cs)) :=
      funext (clause_codec_exact p cs size hd rel)
    rw [step]
    have allCs : (List.finRange p.rows.length).map (fun j=>cs.get (Fin.cast size j))=cs := by
      apply List.ext_getElem
      · simp [size]
      · intro j hj hk
        simp [List.get_eq_getElem]
    let g : F → List Word := fun c=>(clauseWires c).map (fixedWireCode cs)
    calc
      _ = ((List.finRange p.rows.length).map (fun j=>cs.get (Fin.cast size j))).map g := by
        rw [List.map_map]
        rfl
      _ = cs.map g := congrArg (List.map g) allCs
      _ = _ := by rw [List.map_map];rfl
  · unfold LegalClauseBank.chainRows
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro v _
    unfold VariableAddress.chain concreteChain
    rw [internal_codec_exact p cs size hd hc rel v,external_codec_exact p cs size hd rel v]
    exact chainScopes_map _ _ _

#print axioms all_coded_rows_exact
#print axioms clause_codec_exact
#print axioms external_codec_exact
#print axioms chainScopes_map
#print axioms internal_codec_exact
end
end SharpETH.Fixed.Producer
