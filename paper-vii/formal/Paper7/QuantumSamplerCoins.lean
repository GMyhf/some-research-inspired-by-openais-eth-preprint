import Paper7.QuantumOutputSampler

/-! The finite-horizon distribution is the count of original tapes on
which the actual prefix reader emits that particular output, divided by
the exact number of independent fair-bit arrays. -/
noncomputable section
namespace Paper7.QuantumSampler
open QuantumSurd QuantumDyadic Filter Topology
instance decBits (n:ℕ):DecidableEq (Bits n):=Nat.rec (motive:=fun n=>DecidableEq (Bits n)) (inferInstanceAs (DecidableEq Unit))
  (fun k ih=>@instDecidableEqProd Bool (Bits k) inferInstance ih) n
def arrays (t:ℕ):(n:ℕ)→List (Tapes n)
  | 0=>[()]
  | n+1=>(coins t).flatMap (fun w=>(arrays t n).map (fun z=>(w,z)))
theorem repeated (xs:List A) (f:A→List B) (n:ℕ) (h:∀a∈xs,(f a).length=n):(xs.flatMap f).length=xs.length*n:=by
  induction xs with
  | nil=>simp
  | cons a as ih=>rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,h a (by simp),ih (fun q eq=>h q (by simp [eq]))];omega
theorem array_count (n t:ℕ):(arrays t n).length=(2^t)^n:=by
  induction n with | zero=>rfl | succ n ih=>rw [arrays,repeated _ _ ((2^t)^n) (fun _ _=>by rw [List.length_map,ih]),QuantumDyadic.total,pow_succ,Nat.mul_comm]
def reports (F:Tree n) (t:ℕ) (y:Bits n):ℕ:=((arrays t n).filter (fun w=>decide (sample F w=some y))).length
theorem step_ (A B:Tree n) (t:ℕ) (b:Bool) (y:Bits n):
    reports (.split A B) t (b,y)=hits (add (total A) (total B)) (total A) t (if b then .one else .zero)*
      reports (if b then B else A) t y:=by
  let P:=add (total A) (total B)
  let wanted:Decision:=if b then .one else .zero
  let C:=if b then B else A
  let test:=fun w=>walk P (total A) 0 0 w
  let subset:=fun w=>(arrays t n).filter (fun z=>decide (sample (.split A B) (w,z)=some (b,y)))
  have pair_ (u v:Bool) (x z:Bits n):((u,x):Bits (n+1))=(v,z) ↔ u=v ∧ x=z:=
    @Prod.mk.injEq Bool (Bits n) u x v z ▸ Iff.rfl
  have each (w:List Bool) (z:Tapes n):decide (sample (.split A B) (w,z)=some (b,y))=
      if test w=wanted then decide (sample C z=some y) else false:=by
    cases b <;>cases hm:walk (add (total A) (total B)) (total A) 0 0 w <;>
      cases ha:sample A z <;>cases hb:sample B z <;>
      simp [sample,P,wanted,C,test,hm,ha,hb,pair_]
  have row (w:List Bool): (subset w).length=if test w=wanted then reports C t y else 0:=by
    unfold subset;simp only [each];split <;>simp [reports]
  have sum_ (ws:List (List Bool)):(ws.flatMap subset).length=((ws.map test).filter (·==wanted)).length*reports C t y:=by
    induction ws with
    | nil=>simp
    | cons w ws ih=>
      rw [List.flatMap_cons,List.length_append,row,ih,List.map_cons]
      by_cases h:test w=wanted <;>simp [h,Nat.succ_mul];omega
  unfold reports;change (((coins t).flatMap (fun w=>(arrays t n).map (fun z=>(w,z)))).filter _).length=_
  rw [List.filter_flatMap]
  calc
    _=((coins t).flatMap subset).length:=by
      simp only [List.length_flatMap,List.filter_map,List.length_map,Function.comp_def,subset]
    _=_:=sum_ _
theorem concrete (F:Tree n) (t:ℕ) (y:Bits n):massAt t F y=(reports F t y:ℝ)/((2:ℝ)^t)^n:=by
  induction F with
  | leaf a=>cases y;simp [massAt,reports,arrays,sample]
  | split A B ih jh=>
    rcases y with ⟨b,y⟩;cases b
    · rw [step_];simp only [massAt,share,Bool.false_eq_true,if_false,Nat.cast_mul,pow_succ,ih];ring
    · rw [step_];simp only [massAt,share,if_true,Nat.cast_mul,pow_succ,jh];ring
theorem original (F:Tree n) (h:Nonnegative F) (pos:0<value (total F)) (y:Bits n):
    Tendsto (fun t=>(reports F t y:ℝ)/(arrays t n).length) atTop (𝓝 (value (weight F y)/value (total F))):=by
  simpa only [concrete,array_count,Nat.cast_pow,Nat.cast_ofNat] using distribution F h pos y
#print axioms original
end Paper7.QuantumSampler
end
