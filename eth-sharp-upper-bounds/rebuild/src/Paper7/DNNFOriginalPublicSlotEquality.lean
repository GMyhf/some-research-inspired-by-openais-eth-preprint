import Paper7.DNNFOriginalPublicMatchWriter
import Paper7.DNNFOriginalPublicClauseOrigins

/-! Instantiate a slot match on real original literal digits and on
the particular bank found by its original left-first leaf ordinal. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape Interpreter BagScan OrdinaryFile.Writer

def hits (key : Fin a→Bool) (slot : Port a→Bool):=slot .present && decide (∀j,key j=slot (.bit j))

theorem named (x : Fin m) (v : Option (Fin m)) : hits (addressBits x) (pins (Equiv.refl (Fin m)) v)=decide (v=some x):=by
  cases v with
  | none=>simp [pins,hits]
  | some y=>
    apply Bool.eq_iff_iff.mpr
    simp only [hits,pins,Option.isSome_some,Bool.true_and,decide_eq_true_eq,Option.some.injEq,wordValue,Equiv.refl_apply]
    change (∀j,addressBits x j=addressBits y j) ↔ y=x
    exact ⟨fun e=>(addressBits_inj m (funext e)).symm,fun e j=>e ▸ rfl⟩

theorem occurs (b : Finset (Fin m)) (w : ℕ) (fits : b.card≤w) (x : Fin m) :
    let K:=bankPins (w:=w) (Equiv.refl (Fin m)) (Coordinates.listing (Equiv.refl _) b).values
    (List.finRange w).any (fun j=>hits (addressBits x) (fun p=>K (j,p)))=decide (x∈b):=by
  let vs:=(Coordinates.listing (Equiv.refl (Fin m)) b).values
  have len : vs.length≤w:=(Coordinates.list_length _ b) ▸ fits
  change (List.finRange w).any (fun j=>hits (addressBits x) (pins (Equiv.refl _) vs[j.val]?))=_
  simp only [named]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨j,h⟩
    exact (Coordinates.list_mem _ b x).mp (List.mem_of_getElem? h)
  · intro member
    obtain ⟨i,h⟩:=List.getElem?_of_mem ((Coordinates.list_mem _ b x).mpr member)
    exact ⟨⟨i,(List.getElem?_eq_some_iff.mp h).1.trans_le len⟩,h⟩

def prepared {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=
  let a:=addressWidth m
  let xs:=(sourceCodec (address m)).bits (s,F)
  rows 0 (input xs) (allRows xs.length a w (entries a 0 (erased s)))

theorem slot_at {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (r : Fin F.length) (i : Fin (F.get r).length)
    (k : Fin (paths s).length) (raw : List (Fin m)) (hit : bagAt s ((paths s).get k)=some raw) (j : Fin w) (t : ℕ) :
    let a:=addressWidth m
    let xs:=(sourceCodec (address m)).bits (s,F)
    let d:=literalBase a s F r.val i.val
    let f:=location (after xs.length a w k.val) a j.val
    let K:=(Coordinates.listing (Equiv.refl (Fin m)) raw.toFinset).values
    f+1+a≤t → rows 0 (prepared s F w) (matchRows d f t a) t=decide (K[j.val]?=some ((F.get r).get i).1):=by
  let a:=addressWidth m
  let xs:=(sourceCodec (address m)).bits (s,F)
  let d:=literalBase a s F r.val i.val
  let f:=location (after xs.length a w k.val) a j.val
  let K:=(Coordinates.listing (Equiv.refl (Fin m)) raw.toFinset).values
  let v:=((F.get r).get i).1
  change f+1+a≤t → rows 0 (prepared s F w) (matchRows d f t a) t=decide (K[j.val]?=some v)
  intro valid
  have df:=original_bits s F r i
  have upstream : xs.length≤f:=by dsimp [f,location,after];omega
  have bounds : d+a<xs.length:=df.1
  have original (h : Fin a) : prepared s F w (d+h.val:ℕ)=addressBits v h:=
    (stable _ xs.length a w _ _ (by have:=h.isLt;omega)).trans (df.2.1 h)
  have bag:=at_ordinal s F w k raw hit j
  have flag : prepared s F w f=pins (Equiv.refl _) K[j.val]? .present:=bag .present
  have slot (h : Fin a) : prepared s F w (f+1+h.val:ℕ)=pins (Equiv.refl _) K[j.val]? (.bit h):=by
    have eq : f+1+h.val=spot f (.bit h):=by simp [spot,offset];omega
    rw [eq];exact bag (.bit h)
  rw [exact_match _ _ _ _ _ (by omega) valid]
  change (prepared s F w f && decide (∀h:Fin a,prepared s F w (d+h.val:ℕ)=prepared s F w (f+1+h.val:ℕ)))=_
  simp only [original,flag,slot]
  exact named v K[j.val]?

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan.slot_at
