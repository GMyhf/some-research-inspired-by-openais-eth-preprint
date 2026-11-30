import Paper7.NativeGraphEmbeddedStream
import Paper7.NativeGraphPhysicalPlacement
import Paper7.NativePhysicalGraphQueryFile
import Paper7.NativeFamilyGuardTemplate

/-! Measure the compact bare endpoints and the original dyadic query
dimensions together. The input contains fourteen source fields. Five
additional counters are constructed from the real source; the bounded
copy keeps the complete original ring and mode bytes. -/
namespace Paper7.NativeGraphQuery
open NativeGraphMeasure NativeGraphFrame NativePhysicalSlots.Packing NativePhysicalSlots.Stream NativePhysicalSlots.File NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat PermissionBareRecordRelation PermissionExposedPublicPowers
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def given (E V B a w ell n d K p g t q i:ℕ):Fin 14→ℕ:=![E,V,B,a,w,ell,n,d,K,p,g,t,q,i]
def firstFour (f:Fin 14→Term k):Fin 4→Term k:=fun i=>f (Fin.castLE (by decide) i)
def payload (f:Fin 14→Term k):Term k:=(((f 5).plus (.constant 1)).times ((f 6).plus (.constant 1))).times (f 4)
def modes (f:Fin 14→Term k):Term k:=((((Term.constant 3).times (f 0)).times ((f 0).plus (.constant 1))).times (f 8)).times (f 4)
def reserve (f:Fin 14→Term k):Term k:=
  ((((NativeGraphMeasure.budget (firstFour f)).plus (Family.Window.term f (NativeFamilyGuard.parameters 14))).plus (payload f)).plus (modes f)).plus (.constant 128)
def size_ (v:Fin 14→ℕ):ℕ:=sum_ (v 0) (v 1) (v 2) (v 3)+(NativeFamilyGuard.parameters 14).eval v+
  (v 5+1)*(v 6+1)*v 4+(3*v 0)*(v 0+1)*v 8*v 4+128
theorem reserved (f:Fin 14→Term k) (v:Fin k→ℕ):(reserve f).eval v=size_ (Family.Window.args f v):=by
  simp only [reserve,payload,modes,Term.plus,Term.eval,Bin.eval,Term.times_value,Family.Window.term_value,budget_]
  rfl

def orig (h:14≤k) (j:Fin 14):Term k:=.var (Fin.castLE h j)
def observed (v:Fin 14→ℕ):Fin 19→ℕ:=found v (v 1) (v 2) (v 4) (6*v 3) (v 7)
def pre (v:Fin 14→ℕ) (xs:List Bool):List Bool:=view (memory xs) 0 (size_ v)
def measured (v:Fin 14→ℕ) (xs:List Bool):Input:=RawFamily.binarySource (by decide:19≤252) (observed v) (pre v xs)
def U:Term 14:=reserve Term.var
def emitter:Plan 19:=frame (by decide:19≤252) (fun i=>unary (by decide:19≤252) i (.var i))
  (interval (.constant 0) (reserve (orig (by decide:14≤19))))
def survey:Plan 14:=discover U U (.var 1) (.var 2) (.var 4) ((Term.constant 6).times (.var 3)) (.var 7) emitter

theorem at_U (v:Fin 14→ℕ):U.eval v=size_ v:=reserved Term.var v
theorem oldFields (v:Fin 14→ℕ):Family.Window.args (orig (by decide:14≤19)) (observed v)=v:=by
  funext j
  change (observed v) (Fin.castLE (by decide:14≤19) j)=v j
  rw [show Fin.castLE (by decide:14≤19) j=j.castSucc.castSucc.castSucc.castSucc.castSucc from Fin.ext rfl]
  simp only [observed,found,extend,Fin.lastCases_castSucc]
theorem measured_size (v:Fin 14→ℕ):(reserve (orig (by decide:14≤19))).eval (observed v)=size_ v:=by rw [reserved,oldFields]

theorem every (v:Fin 14→ℕ) (i:Fin 14):v i<size_ v:=by
  have h:=NativeFamilyGuard.parameters_bound v i;unfold size_;omega
theorem extra (v:Fin 14→ℕ) (words_:W (v 3)≤v 0+1) (axis:v 7≤v 3):
    (∀j,(observed v) j≤size_ v) ∧ 2^(6*v 3)<size_ v ∧ 2^(v 7)<size_ v:=by
  let a:=v 3;let E:=v 0;let N:=size_ v
  have pos:E+1<N:=by unfold N size_ sum_;omega
  have w:W a<N:=words_.trans_lt pos
  have W_:2^(6*a)=W a:=pow_mul 2 6 a
  have s:2^(v 7)<N:=(Nat.pow_le_pow_right (by decide) axis).trans_lt ((Nat.pow_le_pow_left (by decide:2≤64) a).trans_lt w)
  refine ⟨?_,W_ ▸ w,s⟩
  intro i
  have more {k:ℕ} (z:Fin k→ℕ) (t:ℕ) (ht:t≤N) (hz:∀j,z j≤N):∀j,extend z t j≤N:=by
    intro j;refine Fin.lastCases ?_ (fun i=>?_) j
    · simpa only [extend,Fin.lastCases_last] using ht
    · simpa only [extend,Fin.lastCases_castSucc] using hz i
  apply more _ _ s.le _ i
  apply more _ _ (W_ ▸ w.le)
  apply more _ _ ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (every v 4).le)
  apply more _ _ ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (every v 2).le)
  exact more _ _ ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (every v 1).le) (fun j=>(every v j).le)

theorem measure_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^b) ∧
    ∀(v:Fin 14→ℕ) (xs:List Bool),W (v 3)≤v 0+1→v 7≤v 3→f (RawFamily.binarySource (by decide:14≤252) v xs)=measured v xs:=by
  obtain ⟨D,o,f,A,b,cost,emitted⟩:=physical (by decide:14≤252) (family U U) survey U (top U U)
  refine ⟨D,o,f,A,b,cost,?_⟩;intro v xs words_ axis
  let m:=rows 0 (memory xs) ((family U U).rows v);let C:=(top U U).eval v;let N:=size_ v
  have bu:U.eval v=N:=at_U v
  have pos:0<N:=(Nat.zero_le _).trans_lt (every v 0)
  obtain ⟨grid,keep⟩:=power_grid U U v (memory xs)
  obtain ⟨all_,word_,mask⟩:=extra v words_ axis
  have exp_:((Term.constant (k:=14) 6).times (.var 3)).eval v=6*v 3:=by rw [Term.times_value];rfl
  have walked:=discovered U U (.var 1) (.var 2) (.var 4) ((Term.constant 6).times (.var 3)) (.var 7) emitter v m C grid
    (bu ▸ every v 1) (bu ▸ every v 2) (bu ▸ every v 4) (by rw [bu,exp_];exact word_) (bu ▸ mask)
  change text_ (U.eval v) m C survey v=text_ (U.eval v) m C emitter (observed v) at walked
  have room:N≤C:=by change N≤U.eval v+((inc U).times (inc U)).eval v;rw [bu];omega
  let q:=reserve (orig (by decide:14≤19));let z:=observed v
  have qv:q.eval z=N:=measured_size v
  have copied:=interval_ (.constant 0) q N z m C (qv ▸ le_rfl) (by rw [qv];change 0+N≤C;omega)
  rw [qv] at copied
  have bytes:view m 0 N=pre v xs:=view_congr _ _ _ _ (fun j hj=>keep _ (by rw [bu];omega))
  have frame_:=framed (by decide:19≤252) Term.var (interval (.constant 0) q) z m C N all_
  have actual:Fields.bits (f (RawFamily.binarySource (by decide:14≤252) v xs))=Fields.bits (measured v xs):=by
    apply (emitted v xs (bu ▸ pos)).trans;apply walked.trans;rw [bu];apply frame_.trans;rw [copied]
    change Fields.bits (RawFamily.binarySource (by decide:19≤252) z (view m 0 N))=_;rw [bytes];rfl
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word actual).trans (Fields.word_bits _))
end Paper7.NativeGraphQuery
#print axioms Paper7.NativeGraphQuery.measure_file
