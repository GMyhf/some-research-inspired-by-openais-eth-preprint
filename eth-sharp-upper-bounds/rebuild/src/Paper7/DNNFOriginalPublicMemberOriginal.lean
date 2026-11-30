import Paper7.DNNFOriginalPublicMemberKernel

/-! The complete generated slot stream computes membership of the
actual original literal in the actual original bag. The stored bag
directory and sorted slots were obtained from the single raw file. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape Interpreter BagScan OrdinaryFile.Writer

theorem member_original {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (r : Fin F.length)
    (i : Fin (F.get r).length) (k : Fin (paths s).length) (raw : List (Fin m))
    (hit : bagAt s ((paths s).get k)=some raw) (fits : raw.toFinset.card≤w) (t : ℕ) :
    let a:=addressWidth m
    let xs:=(sourceCodec (address m)).bits (s,F)
    let d:=literalBase a s F r.val i.val
    let b:=after xs.length a w k.val
    location b a w≤t → rows 0 (prepared s F w) (memberRows d b t a w) t=decide (((F.get r).get i).1∈raw.toFinset) :=by
  let a:=addressWidth m
  let xs:=(sourceCodec (address m)).bits (s,F)
  let d:=literalBase a s F r.val i.val
  let b:=after xs.length a w k.val
  let K:=(Coordinates.listing (Equiv.refl (Fin m)) raw.toFinset).values
  let x:=((F.get r).get i).1
  change location b a w≤t → rows 0 (prepared s F w) (memberRows d b t a w) t=decide (x∈raw.toFinset)
  intro enough
  have original:=original_bits s F r i
  have prev : xs.length≤b:=by dsimp [b,after];omega
  have head : d+a<xs.length:=original.1
  have lastPos : b≤location b a w:=by simp [location]
  have room (j : ℕ) (hj : j<w) : location b a j+1+a≤t:=by
    have mul:=(Nat.mul_le_mul_right (a+1) (show j+1≤w from hj))
    rw [Nat.succ_mul] at mul
    unfold location at enough ⊢;omega
  have rd : d+a≤t:=by omega
  rw [member_value _ _ _ _ _ _ rd room]
  have slot (j : Fin w) : observed (prepared s F w) d (location b a j.val) a=decide (K[j.val]?=some x):=by
    have semantic:=slot_at s F w r i k raw hit j t (room j.val j.isLt)
    rw [exact_match _ _ _ _ _ rd (room j.val j.isLt)] at semantic
    exact semantic
  have len : K.length≤w:=(Coordinates.list_length _ raw.toFinset) ▸ fits
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,seen⟩
    rw [slot ⟨j,hj⟩,decide_eq_true_eq] at seen
    exact (Coordinates.list_mem _ raw.toFinset x).mp (List.mem_of_getElem? seen)
  · intro member
    obtain ⟨j,hj⟩:=List.getElem?_of_mem ((Coordinates.list_mem _ raw.toFinset x).mpr member)
    have bound : j<w:=(List.getElem?_eq_some_iff.mp hj).1.trans_le len
    exact ⟨j,bound,(slot ⟨j,bound⟩).trans (by simpa only [decide_eq_true_eq] using hj)⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan.member_original
