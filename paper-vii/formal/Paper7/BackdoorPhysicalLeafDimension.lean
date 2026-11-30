import Paper7.BackdoorPhysicalLeafReady
import Paper7.QuadraticVerifierPhysicalGateState

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original
open Explicit Explicit.Scan CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry CircuitBlocks.Boundary.Source
open NativeBinary CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

theorem prepare_kept (N R S:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):
    agree ((rawSize N R S).eval v) (rows 0 m ((prepare N R S).rows v)) m:=by
  let p:=rawSize N R S;let bk:=(loc N R S).book;let m1:=rows 0 m ((flip N p).rows v)
  have grow:N.eval v≤p.eval v:=by change N.eval v≤N.eval v+N.eval v+(S.times R).eval v+(S.times N).eval v;omega
  have c:=flipped N p v m (fun i:ℕ=>m i) grow (fun i _=>by rw [Nat.zero_add])
  have room:p.eval v+N.eval v≤bk.eval v:=le_rfl
  have r:=rank_written p bk N v m1 (fun i=>m1 (p.eval v+i:ℕ)) (fun _ _=>rfl) room
  simp only [prepare,Family.rows,rows_append];intro i hi;change i<p.eval v at hi;exact (r.2 i (by omega)).trans (c.2 i hi)

open PermissionBareRecordRelation Public PermissionBarePhysicalField
def rankTag (N R S:Term k):Rel (k+1):=
  let row:=((loc N R S).book.up.plus (N.up.times (N.up.plus (.constant 1))))
  .and (.pure_ (less index (N.up.plus (.constant 1)))) (.read (row.plus index))

theorem rank_tag (L:BackdoorCount.Input n r) (B z:Support n) (N R S:Term k) (v:Fin k→ℕ)
    (nv:N.eval v=n) (rv:R.eval v=r) (sv:S.eval v=(occurrences L).length) (j:ℕ):
    let m:=rows 0 (memory (contents L B z)) ((prepare N R S).rows v)
    (rankTag N R S).holds (extend v j) m ((dest N R S).eval v) ↔ j=Bᶜ.card:=by
  let l:=loc N R S;let m:=rows 0 (memory (contents L B z)) ((prepare N R S).rows v)
  let C:=(dest N R S).eval v;let a:=l.book.eval v
  have data:=ready L B z N R S v nv rv sv
  have end_:C=a+(n+1)*(n+1):=by change (endRank l.book N).eval v=_;rw [rank_end,nv]
  change (less index (N.up.plus (.constant 1))).holds (extend v j) ∧
    (((l.book.up.plus (N.up.times (N.up.plus (.constant 1)))).plus index).eval (extend v j)<C ∧
    m (((l.book.up.plus (N.up.times (N.up.plus (.constant 1)))).plus index).eval (extend v j))=true) ↔ j=Bᶜ.card
  simp only [less_,Term.plus,Term.eval,Bin.eval,index_value,Term.times_value,Term.lifted,nv]
  change (j<n+1 ∧ a+n*(n+1)+j<C ∧ m (a+n*(n+1)+j:ℕ)=true) ↔ _
  have fit:Bᶜ.card≤n:=by simpa using Finset.card_le_univ Bᶜ
  by_cases within:j<n+1
  · have h:=data.rank n (Nat.lt_succ_self n) j within
    change m (a+n*(n+1)+j:ℕ)=decide (CompactRank.count (memAt Bᶜ) n=j) at h
    have offset:a+n*(n+1)+j<C:=end_.symm ▸ RankReduction.Physical.GateQueries.within a (n+1) (n+1) n j (Nat.lt_succ_self _) within
    rw [h,size,decide_eq_true_eq];exact ⟨fun h=>h.2.2.symm,fun h=>⟨within,offset,h.symm⟩⟩
  · simp only [within,false_and];exact ⟨False.elim,fun eq=>within (by rw [eq];exact Nat.lt_succ_of_le fit)⟩

end Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original.rank_tag

