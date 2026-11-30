import Paper7.NativeDfsScheduleRow

/-! At depth zero the actual source logarithm gives floor(lambda/131072).
Each following physical iteration halves that floor and adds twice
the result to the preceding exponent. All previous depths remain
available in the same RAM. -/
namespace Paper7.NativeDfsSchedule
open NativePrinted NativePhysicalSlots.File NativeGraphCounter NativeGraphTable
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBarePhysicalField PermissionBareRecordRelation

def half (base n j:Term k):PermissionBarePhysicalField.Field k:=
  (readLine (startAt base n j) n).quot (input (.constant 2))
def later (base n j:Term k):Family k:=
  let a:=readLine ((startAt base n j).plus (plus1 n)) n
  let h:=half base n j
  pair n (startAt base n (plus1 j)) h (a.add ((input (.constant 2)).mul h))

def start (base limit b u s δ:Term k):Family k:=
  let h:=(logField b u s δ).quot (input (.constant 131072))
  pair limit base h ((input (.constant 2)).mul h)
def program (base n b u s δ depth:Term k):Family k:=
  .seq (start base n b u s δ) (.each depth (later base.up n.up index))

theorem advanced (base n j:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (lam:ℕ) (bound:lam≤n.eval v)
    (old:Lines m (at_ (base.eval v) (n.eval v) (j.eval v)) (n.eval v) (levels lam (j.eval v)) (exponent lam (j.eval v))):
    let dst:=at_ (base.eval v) (n.eval v) (j.eval v+1)
    let out:=rows 0 m ((later base n j).rows v)
    agree dst out m ∧ Lines out dst (n.eval v) (levels lam (j.eval v+1)) (exponent lam (j.eval v+1)):=by
  let N:=n.eval v;let J:=j.eval v;let A:=at_ (base.eval v) N J;let B:=at_ (base.eval v) N (J+1)
  let addr:=(startAt base n j).plus (plus1 n);let dst:=startAt base n (plus1 j)
  have a:(startAt base n j).eval v=A:=place ..
  have b:dst.eval v=B:=place ..
  have aa:addr.eval v=A+(N+1):=by change (startAt base n j).eval v+(N+1)=_;rw [a]
  have end_:B=A+(N+1)*2:=after ..
  have lim:levels lam J≤N:=(Nat.div_le_self ..).trans bound
  have e_:exponent lam J≤N:=(exponent_bound ..).trans bound
  have readH:Exact (readLine (startAt base n j) n) v m (dst.eval v) (levels lam J):=
    reading _ _ _ _ _ _ lim (by rw [a,b,end_];omega) (a ▸ old.1)
  have readA:Exact (readLine addr n) v m (dst.eval v) (exponent lam J):=
    reading _ _ _ _ _ _ e_ (by rw [aa,b,end_];omega) (aa ▸ old.2)
  have two:Exact (input (.constant 2)) v m (dst.eval v) 2:=entered .. 
  obtain ⟨hnext,anext⟩:=next lam J
  have h:Exact (half base n j) v m (dst.eval v) (levels lam (J+1)):=hnext ▸ readH.div two (by decide)
  have ar:Exact ((readLine addr n).add ((input (.constant 2)).mul (half base n j))) v m (dst.eval v) (exponent lam (J+1)):=
    anext ▸ readA.plus (two.times h)
  have written_:=written n dst _ _ v m _ _ h ar
  rw [b] at written_;exact written_

theorem built (base n b u s δ depth:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (grid:Powers m (b.eval v) (u.eval v) (base.eval v)) (pos:0<δ.eval v) (live:δ.eval v≤s.eval v)
    (budget:s.eval v≤u.eval v) (lim:s.eval v≤n.eval v):
    let lam:=(s.eval v/δ.eval v).log2;let N:=n.eval v;let B:=base.eval v
    let out:=rows 0 m ((program base n b u s δ depth).rows v)
    agree B out m ∧ ∀i≤depth.eval v,Lines out (at_ B N i) N (levels lam i) (exponent lam i):=by
  let B:=base.eval v;let N:=n.eval v;let lam:=(s.eval v/δ.eval v).log2
  let init:=rows 0 m ((start base n b u s δ).rows v)
  let P:=fun j (z:ℤ→Bool)=>agree B z m ∧ ∀i≤j,Lines z (at_ B N i) N (levels lam i) (exponent lam i)
  have lbound:lam≤N:=(Nat.log2_le_self _).trans ((Nat.div_le_self ..).trans lim)
  have log_:Exact (logField b u s δ) v m B lam:=ratio_log _ _ _ _ _ _ _ grid pos live budget
  have k_:Exact (input (.constant 131072)) v m B 131072:=entered .. 
  have two:Exact (input (.constant 2)) v m B 2:=entered .. 
  let first_:=(logField b u s δ).quot (input (.constant 131072))
  have zero:Exact first_ v m B (lam/131072):=log_.div k_ (by decide)
  have both:=written n base first_ _ v m _ _ zero (two.times zero)
  have initial:P 0 init:=by
    refine ⟨both.1,?_⟩
    intro i hi
    obtain rfl:i=0:=Nat.eq_zero_of_le_zero hi
    rw [(first lam).1,(first lam).2];simpa only [at_,Nat.mul_zero,Nat.add_zero] using both.2
  have all_:=folded (later base.up n.up index) depth v init P initial (by
    intro j _ mem prev
    let t:=extend v j
    have step:=advanced base.up n.up index t mem lam
    simp only [t,Term.lifted,index_value] at step
    obtain ⟨save,cur⟩:=step lbound (prev.2 j le_rfl)
    have eq:at_ B N (j+1)=at_ B N j+(N+1)*2:=after ..
    have inc:∀i≤j,at_ B N i≤at_ B N j:=fun i hi=>Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
    refine ⟨fun i hi=>(save _ (hi.trans_le (Nat.le_add_right ..))).trans (prev.1 _ hi),?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with below|rfl
    · have prev_:=prev.2 i (Nat.le_of_lt_succ below);have bound_:=inc i (Nat.le_of_lt_succ below)
      constructor
      · intro q hq;apply (save _ (by rw [eq];omega)).trans (prev_.1 q hq)
      · intro q hq;apply (save _ (by rw [eq];omega)).trans (prev_.2 q hq)
    · exact cur)
  exact (congrArg (P (depth.eval v)) (rows_append ((start base n b u s δ).rows v)
    ((Family.each depth (later base.up n.up index)).rows v) m)).mpr all_
end Paper7.NativeDfsSchedule
#print axioms Paper7.NativeDfsSchedule.built
