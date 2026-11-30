import Paper7.AlgebraPermissionExposedAutomaticLayout
import Paper7.PermissionBareHeaderFile

/-! For a core with individually charged variables, the initial
header is read directly from its sole compact signed file. One fixed
ordinary transducer prints the complete selected physical RAM window. -/
set_option maxHeartbeats 2000000
namespace Paper7.PermissionExposedBareLayout
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedRawLayoutFile
  PermissionExposedAutomaticLayout PermissionExposedMeasuredLayout PermissionExposedPackingBits
  PermissionExposedBucketEndpoint PermissionExposedFirstFit PermissionExposedSourceFlags
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter NativeBinary CircuitLanguages ReductionLanguages
open scoped Classical Matrix
def maxT:Term 5:=let U:=highT X.up M.up PermissionExposedAutomaticLayout.h
  liveT (baseT limit.up U) PermissionExposedAutomaticLayout.h (PermissionExposedScheduleRun.boundT U)
def keep:Term 1:=NativeFamilyBounds.feeTerm (.var 0) (NativeFamilyBounds.termFee maxT)

theorem enough {n:ℕ} (F:CNF (Fin n)) (vars:n≤(PermissionIndexedFile.write F).length):
    let K:=total F;let q:=bins_ F;let r:=slots_ F
    address F+cells K q r≤keep.eval (fun _=>(PermissionIndexedFile.write F).length):=by
  let L:=(PermissionIndexedFile.write F).length;let v:=dim F;let z:=extend v (total F)
  let U:=highT X.up M.up PermissionExposedAutomaticLayout.h;let S:=PermissionExposedScheduleRun.boundT U
  have bytes:=PermissionIndexedFile.length F
  change L=3*width n F.length+1+F.length+OrdinaryPermissions.lengthSum F*(width n F.length+2) at bytes
  have num:OrdinaryPermissions.lengthSum F=total F:=rfl
  rw [num] at bytes
  have small:total F≤total F*(width n F.length+2):=Nat.le_mul_of_pos_right _ (by omega)
  have vv:∀i,v i≤L:=by
    intro i;fin_cases i
    · change width n F.length≤L;omega
    · change F.length≤L;omega
    · exact le_rfl
    · exact vars
  have zz:∀i,z i≤L:=by
    intro i;apply Fin.lastCases (motive:=fun i=>z i≤L) _ _ i
    · change extend v (total F) (Fin.last 4)≤L;rw [extend,Fin.lastCases_last];omega
    · intro j;simpa only [z,extend,Fin.lastCases_castSucc] using vv j
  have fee:=NativeFamilyBounds.term_bound maxT z L zz
  have hv:PermissionExposedAutomaticLayout.h.eval z=total F:=by simp only [z,PermissionExposedAutomaticLayout.h,Preparation.ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have src:=source_sizes F X.up M.up PermissionExposedAutomaticLayout.h z (Term.lifted ..) (Term.lifted ..) hv
  have sv:S.eval z=6*PermissionExposedScheduleNumbers.limit (PermissionExposedGeometry.s F) (PermissionExposedGeometry.m F):=by
    rw [show S=(Term.constant 6).times U from rfl,Term.times_value,src.2];rfl
  have qr:=PermissionExposedScheduleRun.both_fit (PermissionExposedGeometry.s F) (PermissionExposedGeometry.m F)
  have full:maxT.eval z=address F+cells (total F) (S.eval z) (S.eval z):=by
    change (liveT _ _ S).eval z=_;rw [range_,hv];rfl
  rw [full] at fee
  change address F+cells (total F) (bins_ F) (slots_ F)≤_
  rw [keep,NativeFamilyBounds.fee_term]
  exact (Nat.add_le_add_left (increasing (total F) _ _ _ (sv ▸ qr.1) (sv ▸ qr.2)) _).trans fee

theorem ordinary:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃A e:ℕ,
    Preparation.PrintsWithin D out f (fun l=>A*(l+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)),n≤(PermissionIndexedFile.write F).length→
    (∀x,Fintype.card (Fiber F x)≤3)→(∀c∈F,c.length≤3)→
      let k:=total F;let q:=bins_ F;let r:=slots_ F;let es:=endpoint (q:=bins_ F) F
      let dst:=Fields.bits (f (Fields.word (PermissionIndexedFile.write F)))
      (∀i<k,∀h<q+2,∀c:Fin q,∀t<r,dst[address F+place (2*k*q) q r i h c.val t]?=some (values r es i h c.val t)) ∧
        (∀i<k,∀c:Fin q,∀a:Bool,dst[address F+data 0 q i a.toNat c.val]?=some (decide (c=PermissionExposedFirstFit.owner (es i) a))):=by
  obtain ⟨D,out,f,A,e,print_,run⟩:=PermissionBareHeader.binary_file program (.var 0) keep
  refine ⟨D,out,f,A,e,print_,?_⟩;intro n F vars small three
  let L:=(PermissionIndexedFile.write F).length;let v:=dim F;let q:=bins_ F;let r:=slots_ F;let k:=total F
  have bytes:=PermissionIndexedFile.length F
  have cls:F.length≤L:=by change F.length≤(PermissionIndexedFile.write F).length;omega
  have file:=run n F vars cls
  let mem:=rows 0 (memory (PermissionIndexedFile.write F)) (program.rows v)
  have read_ (j:ℕ) (hj:j<keep.eval (fun _=>L)):
      (Fields.bits (f (Fields.word (PermissionIndexedFile.write F))))[j]?=some (mem j):=by
    rw [file];change ((List.range (keep.eval (fun _=>L))).map (fun i:ℕ=>mem i))[j]?=some (mem j)
    rw [List.getElem?_map,List.getElem?_range hj];rfl
  have real:=evaluated F small three;have cap:=enough F vars
  constructor
  · intro i hi h hh c t ht
    exact (read_ _ ((Nat.add_lt_add_left (slot_inside k q r i h c.val t hi hh c.isLt ht) _).trans_le cap)).trans (congrArg some (real.1 i hi h hh c t ht))
  · intro i hi c a
    exact (read_ _ ((Nat.add_lt_add_left (port_inside k q r i c a hi) _).trans_le cap)).trans (congrArg some (real.2 i hi c a))

#print axioms enough
#print axioms ordinary
end Paper7.PermissionExposedBareLayout
