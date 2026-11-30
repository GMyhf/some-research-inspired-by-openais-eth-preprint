import Paper7.NativeGuardLive
import Paper7.NativeFamilyMemory
import Paper7.QuadraticVerifierPhysicalOutputWord
import Paper7.QuadraticVerifierPhysicalStreamCount

/-! A fixed replay body can export any parameter-addressed word after
its own true stop bit. The export guard uses only computed scratch.
No intermediate iteration needs to move the live RAM bank. -/
namespace Paper7.NativeDfsReplayExport
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.Walsh
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def safe (a W:Term k):Term k:=a.plus (W.plus (W.plus (.constant 3)))
def live (F:Family k) (a W:Term k):Term k:=(NativeFamilyGuard.ceiling F (.constant 0)).plus (safe a W)
def program (F:Family k) (a W:Term k):Family k:=
  .seq F (NativeGuardLive.code (Exported.records W a (safe a W)) (.constant 0) (live F a W))

theorem limits (F:Family k) (a W:Term k) (v:Fin k→ℕ):
    let L:=(live F a W).eval v;let s:=(safe a W).eval v;let h:=W.eval v
    a.eval v+h≤s ∧ 2+h+h≤s ∧ s≤L ∧ Inside (L+1) (F.rows v):=by
  have base:=NativeFamilyGuard.inside_ceiling F (.constant 0) v
  simp only [safe,live,Term.plus,Term.eval,Bin.eval]
  exact ⟨by omega,by omega,by omega,NativeFamilyMemory.weaken base (by omega)⟩

theorem iteration (F:Family k) (a W:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:ℕ)
    (again:∀i<p,iterateRows (F.rows v) m (i+1) 0=false):
    ∀i≤p,∀j:ℕ,j≤(live F a W).eval v→
      iterateRows ((program F a W).rows v) m i j=iterateRows (F.rows v) m i j:=by
  let L:=(live F a W).eval v
  intro i hi
  induction i with
  | zero=>intro j _;rfl
  | succ i ih=>
    let old:=iterateRows ((program F a W).rows v) m i
    let ref_:=iterateRows (F.rows v) m i
    let mid:=rows 0 old (F.rows v)
    have other:=ih (Nat.le_of_succ_le hi)
    have eq_ (j:ℕ) (h:j≤L):mid j=iterateRows (F.rows v) m (i+1) j:=
      NativeFamilyMemory.congr_below (L+1) _ old ref_ (limits F a W v).2.2.2
        (fun x hx=>other x (Nat.le_of_lt_succ hx)) j (Nat.lt_succ_of_le h)
    have no:mid 0=false:=(eq_ 0 (Nat.zero_le _)).trans (again i hi)
    intro j hj
    change rows 0 old ((program F a W).rows v) j=_
    rw [program,Family.rows,rows_append,NativeGuardLive.value _ _ _ v mid j hj]
    change (if mid 0 then _ else mid j)=_
    rw [no];exact eq_ j hj

theorem terminal (F:Family k) (a W:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:ℕ)
    (again:∀i<p,iterateRows (F.rows v) m (i+1) 0=false)
    (stop:iterateRows (F.rows v) m (p+1) 0=true):
    let out:=iterateRows ((program F a W).rows v) m (p+1);let ref_:=iterateRows (F.rows v) m (p+1);let h:=W.eval v
    out 0=true ∧ view out 1 (h+1+h)=Exported.word (view ref_ (a.eval v) h):=by
  let L:=(live F a W).eval v;let h:=W.eval v;let o:=a.eval v;let s:=(safe a W).eval v
  let old:=iterateRows ((program F a W).rows v) m p
  let mid:=rows 0 old (F.rows v);let ref_:=iterateRows (F.rows v) m (p+1)
  let out:=iterateRows ((program F a W).rows v) m (p+1)
  let exp:=rows 0 mid (Exported.outputRows h o s)
  obtain ⟨fits,lower,preserved,bounded⟩:=limits F a W v
  change o+h≤s at fits;change 2+h+h≤s at lower;change s≤L at preserved
  have same (j:ℕ) (hj:j≤L):mid j=ref_ j:=
    NativeFamilyMemory.congr_below (L+1) _ old (iterateRows (F.rows v) m p) bounded
      (fun x hx=>iteration F a W v m p again p le_rfl x (Nat.le_of_lt_succ hx)) j (Nat.lt_succ_of_le hj)
  have yes:mid 0=true:=(same 0 (Nat.zero_le _)).trans stop
  have written (j:ℕ) (hj:j≤L):out j=exp j:=by
    change rows 0 old ((program F a W).rows v) j=_
    rw [program,Family.rows,rows_append,NativeGuardLive.value _ _ _ v mid j hj]
    change (if mid 0 then rows 0 mid ((Exported.records W a (safe a W)).rows v) j else _)=_
    rw [yes,if_pos rfl,Exported.printed]
  have packed:=Exported.packed h o s mid fits lower
  have bytes:view mid o h=view ref_ o h:=view_congr _ _ _ _ (fun i hi=>same _ (by omega))
  exact ⟨(written 0 (Nat.zero_le _)).trans (packed.1.trans yes),
    (view_congr out exp 1 (h+1+h) (fun i hi=>written _ (by omega))).trans
      (packed.2.trans (congrArg Exported.word bytes))⟩

end Paper7.NativeDfsReplayExport
#print axioms Paper7.NativeDfsReplayExport.terminal
