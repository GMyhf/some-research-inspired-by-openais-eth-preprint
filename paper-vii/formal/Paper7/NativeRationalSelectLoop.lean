import Paper7.NativeRationalSelectRound
import Paper7.NativeConvPairProgram

namespace Paper7.NativeRationalSelectLoop
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def body (k data bound acc:Term h):Family (h+1):=
  NativeRationalSelectRound.program k.up
    (data.up.plus ((NativeRationalSelectRound.size k).up.times (.var (Fin.last h)))) bound.up acc.up
def loop (k data bound acc N:Term h):Family h:=.each N (body k data bound acc)
def steps (k data bound acc:Term h) (v:Fin h→ℕ) (j:ℕ):List Row:=
  (List.range j).flatMap (fun i=>(body k data bound acc).rows (extend v i))
def program (k data bound acc N:Term h):Family h:=
  .seq (NativeConvPairLoop.initial (NativeRationalSelectRound.width k) acc) (loop k data bound acc N)

theorem computed (k data bound acc N:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (z:ℕ→ℤ×ℕ) (A:ℕ)
    (bounds:∀i<N.eval v,(z i).1.natAbs<2^k.eval v ∧ (z i).2<2^(k.eval v+1))
    (as_:A<2^(k.eval v+1))
    (df:data.eval v+2*(k.eval v+1)*N.eval v≤acc.eval v) (tf:bound.eval v+(k.eval v+1)≤acc.eval v)
    (zb:∀i<N.eval v,view m (data.eval v+2*(k.eval v+1)*i) (2*(k.eval v+1))=NativeRational.pairBits (k.eval v+1) (z i))
    (initial:view m (acc.eval v) (2*(k.eval v+1))=NativeRational.pairBits (k.eval v+1) (0,1))
    (tb:view m (bound.eval v) (k.eval v+1)=BitStream.low (k.eval v+1) A [])
    (j:ℕ) (within:j≤N.eval v):
    let out:=rows 0 m (steps k data bound acc v j)
    (∀i:ℕ,i<acc.eval v → out i=m i) ∧
      view out (acc.eval v) (2*(k.eval v+1))=
        NativeRational.pairBits (k.eval v+1) (NativeRational.select A z j):=by
  induction j with
  | zero=>exact ⟨fun _ _=>rfl,initial⟩
  | succ j ih=>
    have old:=ih (by omega)
    let now:=rows 0 m (steps k data bound acc v j)
    have idx:j<N.eval v:=by omega
    have fit:data.eval v+2*(k.eval v+1)*j+2*(k.eval v+1)≤acc.eval v:=by
      have h:=Nat.mul_le_mul_left (2*(k.eval v+1)) idx
      rw [Nat.mul_succ] at h
      omega
    have znow:=(below_view m now (acc.eval v) _ _ old.1 fit).trans (zb j idx)
    have tnow:=(below_view m now (acc.eval v) _ _ old.1 tf).trans tb
    have run_:=NativeRationalSelectRound.computed k.up
      (data.up.plus ((NativeRationalSelectRound.size k).up.times (.var (Fin.last h)))) bound.up acc.up
      (extend v j) now (z j) (NativeRational.select A z j) A
    repeat rw [Term.lifted] at run_
    simp only [NativeRationalSelectRound.size,NativeRationalSelectRound.width,
      Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,extend,Fin.lastCases_last] at run_
    have hit:=run_ (bounds j idx).1 (bounds j idx).2 as_ fit tf znow old.2 tnow
    have nextRows:steps k data bound acc v (j+1)=steps k data bound acc v j++(body k data bound acc).rows (extend v j):=by
      simp only [steps,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    dsimp only
    rw [nextRows,rows_append]
    exact ⟨fun i hi=>(hit.1 i hi).trans (old.1 i hi),hit.2⟩

theorem executed (k data bound acc N:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (z:ℕ→ℤ×ℕ) (A:ℕ)
    (bounds:∀i<N.eval v,(z i).1.natAbs<2^k.eval v ∧ (z i).2<2^(k.eval v+1))
    (as_:A<2^(k.eval v+1))
    (df:data.eval v+2*(k.eval v+1)*N.eval v≤acc.eval v) (tf:bound.eval v+(k.eval v+1)≤acc.eval v)
    (zb:∀i<N.eval v,view m (data.eval v+2*(k.eval v+1)*i) (2*(k.eval v+1))=NativeRational.pairBits (k.eval v+1) (z i))
    (tb:view m (bound.eval v) (k.eval v+1)=BitStream.low (k.eval v+1) A []):
    let out:=rows 0 m ((program k data bound acc N).rows v)
    (∀i:ℕ,i<acc.eval v → out i=m i) ∧
      view out (acc.eval v) (2*(k.eval v+1))=
        NativeRational.pairBits (k.eval v+1) (NativeRational.select A z (N.eval v)):=by
  let start:=rows 0 m ((NativeConvPairLoop.initial (NativeRationalSelectRound.width k) acc).rows v)
  have seed:=NativeConvPairLoop.initialized (NativeRationalSelectRound.width k) acc v m
  have bits:view start (acc.eval v) (2*(k.eval v+1))=NativeRational.pairBits (k.eval v+1) (0,1):=by
    apply NativeRational.pairBits_pack
    · simpa only [Int.cast_zero,encode,ZMod.val_zero] using seed.2.1
    · exact seed.2.2
  have znow:∀i<N.eval v,view start (data.eval v+2*(k.eval v+1)*i) (2*(k.eval v+1))=NativeRational.pairBits (k.eval v+1) (z i):=by
    intro i hi
    apply (below_view m start (acc.eval v) _ _ seed.1 ?_).trans (zb i hi)
    have h:=Nat.mul_le_mul_left (2*(k.eval v+1)) hi
    rw [Nat.mul_succ] at h
    omega
  have tnow:=(below_view m start (acc.eval v) _ _ seed.1 tf).trans tb
  have run_:=computed k data bound acc N v start z A bounds as_ df tf znow bits tnow (N.eval v) le_rfl
  simp only [program,Family.rows,rows_append]
  exact ⟨fun i hi=>(run_.1 i hi).trans (seed.1 i hi),run_.2⟩

end Paper7.NativeRationalSelectLoop
#print axioms Paper7.NativeRationalSelectLoop.executed
