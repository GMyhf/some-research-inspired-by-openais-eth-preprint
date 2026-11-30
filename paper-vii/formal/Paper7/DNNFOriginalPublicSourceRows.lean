import Paper7.DNNFOriginalPublicSiteNumbers

/-! A typed local relation is obtained from the source clause table.
Mask padding has no effect, and combining the actual bag rows is
equivalent to satisfying every original clause. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource BitRows BitStream DefinitionalCNF WordSimulation
open SourceTape SourceTape.BagSource SourceTape.BagSource.LocalTables Origins OrdinaryFile.Writer

def sourceLabel (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (i : Site s):Bag (Fin m):=
  materialBag (Equiv.refl _) (bagWords s i).toFinset w (fun r=>localValue s F w r.val (ordinal s 0 i))

theorem padded_valuation (raw : List (Fin m)) (r : Fin (2^w)):
    let C:=raw.toFinset
    ClauseScan.valuation (ClauseScan.nameList raw) w (bagIndex (Equiv.refl _) C w (rowAssignment (Equiv.refl _) C r)).val =
      ClauseScan.valuation (ClauseScan.nameList raw) w r.val:=by
  let C:=raw.toFinset
  dsimp only
  funext x
  unfold ClauseScan.valuation
  apply congrArg ((List.range w).any)
  funext j
  by_cases yes:(ClauseScan.nameList raw)[j]?=some x
  · have fit:j<C.card:=((List.getElem?_eq_some_iff.mp yes).choose).trans_eq (Coordinates.list_length ..)
    by_cases h:j<w
    · exact congrArg (fun v=>decide ((ClauseScan.nameList raw)[j]?=some x) && v) (index_digit (Equiv.refl _) C w r ⟨j,h⟩ fit)
    · have upper:∀n : Fin (2^w),n.val.testBit j=false:=fun n=>Nat.testBit_lt_two_pow (n.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [upper,upper]
  · simp [yes]

theorem local_padded (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (i : Site s) (r : Fin (2^w)):
    ((reference s F w (ordinal s 0 i)).allowed.run id r)=
      decide (rowAssignment (Equiv.refl _) (sourceLabel s F w i).vars r∈(sourceLabel s F w i).rows):=by
  let C:=(bagWords s i).toFinset
  change localValue s F w r.val (ordinal s 0 i)=decide (_∈(Finset.univ.filter _ : Finset (C→Bool)))
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Bool.decide_coe]
  have low:ordinal s 0 i<(paths s).length:=(siteIndex s i).isLt
  simp only [localValue,dif_pos low,site_words,sourceLabel,materialBag,padded_valuation]

theorem global_mask (raw : List (Fin m)) (w : ℕ) (z : Fin m→Bool):
    bagIndex (Equiv.refl _) raw.toFinset w (fun x=>z x.val)=modelRow raw w z:=by
  apply valueBits_inj w;funext j
  change (bitWord _).getLsbD j.val=(bitWord _).getLsbD j.val
  rw [bitWord_digit,bitWord_digit]
  have len:(ClauseScan.nameList raw).length=raw.toFinset.card:=Coordinates.list_length ..
  by_cases h:j.val<raw.toFinset.card
  · rw [dif_pos h,List.getElem?_eq_getElem (h.trans_eq len.symm)];rfl
  · rw [dif_neg h,List.getElem?_eq_none (by rw [len];omega)];rfl

theorem source_holds (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (good:Proper s F w) (z : Fin m→Bool):
    (treeOf s (sourceLabel s F w)).holds z ↔ Holds F z:=by
  rw [treeOf_holds,←original_models s F w good.connected good.primal good.width z]
  have one (i : Site s):(sourceLabel s F w i).holds z ↔
      complete s F w (outAddr s F w (siteIndex s i).val (modelRow (bagWords s i) w z).val)=true:=by
    let k:=siteIndex s i
    have hit:bagAt s ((paths s).get k)=some (bagWords s i):=(physical_bag s k).trans (congrArg some (site_words s i))
    rw [(local_values s F w good.connected good.primal good.width).2 k _ _ hit]
    change (fun x : (bagWords s i).toFinset=>z x.val)∈Finset.univ.filter _ ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,global_mask,localValue,
      dif_pos (show ordinal s 0 i<(paths s).length from k.isLt),site_words]
    rfl
  constructor
  · intro all_ k raw found
    obtain ⟨i,rfl⟩:=index_onto s k
    have same:=Option.some.inj ((physical_bag s (siteIndex s i)).symm.trans found)
    rw [show raw=bagWords s i from same.symm.trans (site_words s i)]
    exact (one i).mp (all_ i)
  · intro all_ i;apply (one i).mpr
    exact all_ (siteIndex s i) _ ((physical_bag s _).trans (congrArg some (site_words s i)))

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.source_holds
