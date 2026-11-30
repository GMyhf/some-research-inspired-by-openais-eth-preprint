import Paper7.GlobalParityAdviceMenu

/-! For each public length and fixed witness width one common flat word
serves every original input of that length. The proof produces an
existence theorem for the word and a uniform physical algorithm for
using it, in their original quantifier order. -/
noncomputable section
namespace Paper7.GlobalParityAdvice
open NativeDfsControl NativeDfsControl.Files GlobalParityBinaryTower GlobalParityOrdinary GlobalParityRawSamples GlobalParityFourTrials
open GlobalParityMoment QuadraticVerifier.RankReduction.Tape NativeBinary NativePhysicalSlots.Stream PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
theorem any_file {α:Type} (k:α→ℕ) (b:(q:α)→Fin (k q)→Bool):Prints (fun q=>List.ofFn (b q))
    (fun q=>[decide (∃j:Fin (k q),b q j=true)]):=by
  let test:Rel 1:=.ex (.var 0) (.read index)
  apply primitive _ _ (put test);intro q
  let xs:=List.ofFn (b q);let m:=memory xs;let v:=fun _:Fin 1=>xs.length;let cap:=xs.length+1
  have len:xs.length=k q:=List.length_ofFn
  have value:test.holds v m cap↔∃j:Fin (k q),b q j=true:=by
    change (∃i<xs.length,i<xs.length+1 ∧ m (i:ℕ)=true)↔_
    have read_ (i:Fin (k q)):m (i.val:ℕ)=b q i:=by
      rw [show m (i.val:ℕ)=xs.get ⟨i.val,by rw [len];exact i.isLt⟩ from memory_at xs ⟨i.val,by rw [len];exact i.isLt⟩]
      simp only [xs,List.get_eq_getElem,List.getElem_ofFn]
    constructor
    · rintro ⟨i,hi,_,on⟩;let j:Fin (k q):=⟨i,len ▸ hi⟩
      exact ⟨j,(read_ j).symm.trans on⟩
    · rintro ⟨j,on⟩;have h:j.val<xs.length:=by rw [len];exact j.isLt
      exact ⟨j.val,h,by omega,(read_ j).trans on⟩
  change text_ cap m cap (put test) v=_
  rw [one_];simp only [value]
def commonJob (n L:ℕ) (a:Fin (3*(L+1))→RawPair (trialLevel n)) (x:Fin L→Bool):Job:=⟨⟨L,x⟩,n,a⟩
def live (V:Verifier) (n L:ℕ) (x:Fin L→Bool):Prop:=∃w:Fin n→Bool,Accepts V.decider (ReductionLanguages.pair ⟨L,x⟩ w)
theorem common (V:Verifier) (L n:ℕ):∃a:Fin (3*(L+1))→RawPair (trialLevel n),
    ∀x:Fin L→Bool,(∃j,result V (commonJob n L a x) j=true)↔live V n L x:=by
  let i:=trialLevel n
  have big:2*2^n≤Fintype.card (tower i).K:=by
    rw [cardinal,Nat.mul_comm,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (widths (n+1) (Nat.succ_pos _)).1
  obtain ⟨r,good⟩:=GlobalParityCommonAdvice.simultaneous (K:=(tower i).K) L (2^n)
    (fun x:Fin L→Bool=>S V ⟨L,x⟩ n) (by simp) big
  let a:=fun j=>(sampleEquiv i).symm (r j)
  refine ⟨a,?_⟩;intro x;constructor
  · rintro ⟨j,on⟩;by_contra no_
    have zero:=all_zero V ⟨L,x⟩ n no_ (a j)
    change bit (answer (S V ⟨L,x⟩ n) (sampleEquiv i (a j)))=true at on
    rw [zero] at on;exact (by decide:bit (0:GlobalParityBinaryQuadratic.F)≠true) on
  · intro present;obtain ⟨j,on⟩:=good x ((support_present V ⟨L,x⟩ n).mpr present)
    refine ⟨j,?_⟩;change bit (answer (S V ⟨L,x⟩ n) (sampleEquiv i ((sampleEquiv i).symm (r j))))=true
    rw [Equiv.apply_symm_apply,on];decide
theorem advised (V:Verifier):∃f:SampleInput→Input,
    Computes Job.file (fun q=>NativeDfsBatch.collected (record f q) q.size) ∧
    (∀(q:Job) (j:Fin q.size),leastBit (f (selected ⟨q,j⟩)) (result V q j)) ∧
    ∀L n:ℕ,∃a:Fin (3*(L+1))→RawPair (trialLevel n),
      (flat a).length=3*(L+1)*(2*width (trialLevel n)) ∧
      Prints (fun x:Fin L→Bool=>List.ofFn (result V (commonJob n L a x))) (fun x=>[decide (live V n L x)]):=by
  obtain ⟨f,generate,price⟩:=requested V;refine ⟨f,generate,price,?_⟩
  intro L n;obtain ⟨a,all_⟩:=common V L n;refine ⟨a,flat_length a,?_⟩
  apply (any_file (fun _ : Fin L→Bool=>3*(L+1)) (fun x=>result V (commonJob n L a x))).congr
  intro x;apply congrArg (fun t:Bool=>[t]);apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq];exact all_ x
#print axioms advised
end Paper7.GlobalParityAdvice
end
