import Paper7.NativeDfsStateOriginal
import Paper7.NativeDfsFileCallback
/-! Uniform true time/space bounds for the controller. Its transition
reads a status cell, and each call uses the same physical work origin,
also when the number of rounds exceeds every input polynomial. -/
namespace Paper7.NativeDfsControl.Exchange.Controller
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages
open NativeDfsControl.Files

theorem charge (x y:Bits) (u L:ℕ) (bx:x.length≤L) (by_:y.length≤L):
    fee x y u≤116*(L+1)+28*u:=by
  simp only [fee,callPrice,sweepTime,width,source_length,List.length_cons];omega

theorem workspace (x y:Bits) (w L:ℕ) (bx:x.length≤L) (by_:y.length≤L):
    room x y w≤116*(L+1)+16*w:=by
  simp only [room,sweepTime,width,source_length,List.length_cons];omega

theorem spent_le (x:ℕ→Bits) (T:ℕ→ℕ) (n L B:ℕ) (sizes:∀j≤n,(x j).length≤L) (cost:∀j<n,T j≤B):
    spent x T n≤n*(116*(L+1)+28*B):=by
  induction n with
  | zero=>simp [spent]
  | succ n ih=>
    have prev:=ih (fun j hj=>sizes j (by omega)) (fun j hj=>cost j (by omega))
    have add_:fee (x n) (x (n+1)) (T n)≤116*(L+1)+28*B:=(charge _ _ _ _ (sizes n (by omega)) (sizes (n+1) le_rfl)).trans (by have:=cost n (by omega);omega)
    change ((List.range (n+1)).map _).sum≤_
    rw [List.range_succ,List.map_append,List.sum_append,Nat.succ_mul]
    change spent x T n+(fee (x n) (x (n+1)) (T n)+0)≤_
    omega

theorem space_le (x:ℕ→Bits) (W:ℕ→ℕ) (n L B:ℕ) (sizes:∀j≤n,(x j).length≤L) (cost:∀j<n,W j≤B):
    spaceAt x W n≤116*(L+1)+16*B:=by
  induction n with
  | zero=>simp [spaceAt]
  | succ n ih=>
    have prev:=ih (fun j hj=>sizes j (by omega)) (fun j hj=>cost j (by omega))
    have add_:room (x n) (x (n+1)) (W n)≤116*(L+1)+16*B:=(workspace _ _ _ _ (sizes n (by omega)) (sizes (n+1) le_rfl)).trans (by have:=cost n (by omega);omega)
    change ((List.range (n+1)).map _).foldl max 0≤_
    rw [List.range_succ,List.map_append,List.foldl_append]
    exact max_le prev add_

theorem bounded (D:Decider) (o:Fin D.k):∃Z:Decider,∃a:Fin Z.k,∃C e:ℕ,
    ∀(n:ℕ) (x:ℕ→Bits) (L T W:ℕ),0<n→(∀j≤n,(x j).length≤L)→
    (∀j<n,∃u≤T,FileCall.Returns D o (Fields.word (false::x j))
      (Fields.word (decide (j+1=n)::x (j+1))) u W)→
    let P:=C*(L+1)^e
    ∃u≤P+n*(116*(L+1)+28*T),FileCall.Returns Z a (Fields.word (x 0)) (Fields.word (x n)) u (P+16*W):=by
  classical
  obtain ⟨Z,a,B,h,used⟩:=original D o
  have pay:PolyBound (fun n=>B*(2*n+1)^h+116*(n+1)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,poly⟩:=pay;refine ⟨Z,a,C,e,?_⟩;intro n x L T W pos sizes travel
  let clock:ℕ→ℕ:=fun j=>if hj:j<n then (travel j hj).choose else 0
  let stop:ℕ→Bool:=fun j=>decide (j=n)
  have local_ (j:ℕ) (hj:j<n):clock j≤T ∧ FileCall.Returns D o (Fields.word (false::x j)) (Fields.word (stop (j+1)::x (j+1))) (clock j) W:=by
    dsimp only [clock];rw [dif_pos hj];exact (travel j hj).choose_spec
  have route:Runs D o n x clock (fun _=>W) stop:=by
    refine ⟨by simp [stop,Nat.ne_of_lt pos],by simp [stop],?_⟩;intro j hj
    exact ⟨by simp [stop,Nat.ne_of_lt hj],(local_ j hj).2⟩
  obtain ⟨u,hu,run_⟩:=used n x clock (fun _=>W) stop route
  have old:B*((x 0).length+(x n).length+1)^h≤B*(2*L+1)^h:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have:=sizes 0 (by omega);have:=sizes n le_rfl;omega) _)
  have left:=spent_le x clock n L T sizes (fun j hj=>(local_ j hj).1)
  have right:=space_le x (fun _=>W) n L W sizes (fun _ _=>le_rfl)
  have cap:B*(2*L+1)^h+116*(L+1)≤C*(L+1)^e:=poly L;exact ⟨u,by omega,space_mono run_ (by omega)⟩
end Paper7.NativeDfsControl.Exchange.Controller
#print axioms Paper7.NativeDfsControl.Exchange.Controller.bounded
