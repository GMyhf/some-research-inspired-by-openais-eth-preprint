import Paper7.PermissionBareDegreePacking
import Paper7.PermissionBareHeaderFile

/-! The same genuine original compact CNF, with no preloaded B,n,m,q,R
or occurrence count, is enough to reconstruct all first-fit cells.
The returned binary file contains every zero in the physical window. -/
namespace Paper7.PermissionBarePackingFile
open DefinitionalCNF PermissionIndexedFile PermissionDiagonalOrder PermissionExposedRawLayoutFile
  PermissionExposedBucketEndpoint PermissionExposedPackingBits PermissionExposedFirstFit
  PermissionExposedAutomaticLayout PermissionExposedSourceFlags PermissionExposedMeasuredLayout
  PermissionExposedScheduleRun NativeFamilyBounds
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical Matrix

def upper:Term 5:=let U:=highT X.up M.up h;liveT (baseT limit.up U) h (boundT U)
def keep:Term 1:=feeTerm PermissionBareHeader.lengthTerm (termFee upper)
theorem covers {n:ℕ} (F:CNF (Fin n)) (small:n≤(PermissionIndexedFile.write F).length):
    address F+cells (total F) (bins_ F) (slots_ F)≤keep.eval (fun _=>(PermissionIndexedFile.write F).length):=by
  let v:=dim F;let z:=extend v (total F);let s:=PermissionExposedGeometry.s F;let p:=PermissionExposedGeometry.m F
  let U:=highT X.up M.up h;let S:=boundT U;let L:=(PermissionIndexedFile.write F).length
  have hh:h.eval z=total F:=by simp only [h,z,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have source:U.eval z=PermissionExposedScheduleNumbers.limit s p:=(source_sizes F X.up M.up h z (Term.lifted ..) (Term.lifted ..) hh).2
  have sv:S.eval z=6*PermissionExposedScheduleNumbers.limit s p:=by
    change ((Term.constant 6).times U).eval z=_;rw [Term.times_value,source];rfl
  have qr:=both_fit s p
  have room:address F+cells (total F) (bins_ F) (slots_ F)≤upper.eval z:=by
    rw [upper,range_,hh];apply Nat.add_le_add_left
    exact increasing (total F) _ _ _ (sv ▸ qr.1) (sv ▸ qr.2)
  apply room.trans
  rw [keep,fee_term]
  apply term_bound upper z L
  have limits:=PermissionBareHeader.limits F
  have marks:total F≤L:=by
    have id:=(PermissionExposedSourceOrdinal.total_from_file F (total F)).2 (measured F).symm
    have le:total F≤total F*(width n F.length+2):=Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [L];omega
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simpa only [z,extend,Fin.lastCases_last] using marks
  · simp only [z,extend,Fin.lastCases_castSucc]
    fin_cases j
    · exact limits.1.le
    · exact limits.2
    · exact le_rfl
    · exact small

theorem original:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
    PrintsWithin D o f (fun l=>A*(l+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)),n≤(PermissionIndexedFile.write F).length → (∀c∈F,c.length≤3) →
      let q:=bins_ F;let r:=slots_ F;let es:=endpoint (q:=q) F;let K:=total F
      (∀i<K,∃c,fits r (state r es i) (es i) c) →
      let out:=NativeBinary.memory (Fields.bits (f (Fields.word (PermissionIndexedFile.write F))));let a:=address F
      (∀i<K,∀b<q+2,∀c:Fin q,∀t<r,out (a+place (2*K*q) q r i b c.val t:ℕ)=values r es i b c.val t) ∧
      (∀i<K,∀c:Fin q,∀s:Bool,out (a+data 0 q i s.toNat c.val:ℕ)=decide (c=PermissionExposedFirstFit.owner (es i) s)):=by
  obtain ⟨D,o,f,A,e,print_,run⟩:=PermissionBareHeader.binary_file program PermissionBareHeader.lengthTerm keep
  refine ⟨D,o,f,A,e,print_,?_⟩
  intro n F small three;dsimp only;intro space
  let v:=dim F;let L:=(PermissionIndexedFile.write F).length
  let m:=rows 0 (NativeBinary.memory (PermissionIndexedFile.write F)) (program.rows v)
  have complete:=run n F small (PermissionBareHeader.limits F).2
  have correct:=PermissionBareDegreePacking.evaluated F space three
  have limit_:=covers F small
  let a:=address F;let q:=bins_ F;let r:=slots_ F;let k:=total F
  let out:=NativeBinary.memory (Fields.bits (f (Fields.word (PermissionIndexedFile.write F))))
  have at_ (j:ℕ) (good:j<a+cells k q r):out j=m j:=by
    have bound:j<keep.eval (fun _=>L):=good.trans_le limit_
    change NativeBinary.memory _ j=m j;rw [complete]
    have h:=NativeBinary.memory_at (NativeFamilyWindowFile.cells m (keep.eval (fun _=>L))) ⟨j,by simpa [NativeFamilyWindowFile.cells] using bound⟩
    simpa only [NativeFamilyWindowFile.cells,List.get_eq_getElem,List.getElem_map,List.getElem_range] using h
  constructor
  · intro i hi b hb c t ht
    exact (at_ _ (Nat.add_lt_add_left (slot_inside k q r i b c.val t hi hb c.isLt ht) a)).trans (correct.1 i hi b hb c t ht)
  · intro i hi c s
    exact (at_ _ (Nat.add_lt_add_left (port_inside k q r i c s hi) a)).trans (correct.2 i hi c s)

end Paper7.PermissionBarePackingFile
#print axioms Paper7.PermissionBarePackingFile.original
