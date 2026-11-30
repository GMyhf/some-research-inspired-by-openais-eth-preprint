import Paper7.QuadraticVerifierPhysicalReplayCycles

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open WordSimulation.MultiTape Interpreter RecordSource StreamCode

def Contained (M : Machine q k B) (C : Config q k B) (t b : ℕ):Prop:=
  ∀u≤t,∀i : Fin k,-(b:ℤ)≤(run M C u).head i ∧ (run M C u).head i≤(b:ℤ)

theorem head_start (rs : List Row) (m : ℤ→Bool) (i : Fin 2):(frame (source rs) (start m)).head i=0:=by fin_cases i <;>rfl

theorem space (rs : List Row) (m : ℤ→Bool) (p : ℕ) (more:∀j<p,iterateRows rs m (j+1) 0=false):
    Contained hardware (frame (source rs) (start m)) (p*cycleCost rs+ticks rs) (cycleCost rs):=by
  let D:=cycleCost rs;have less:ticks rs<D:=by dsimp [D,cycleCost];omega
  have positive:0<D:=by omega
  intro u cap i
  let j:=u/D;let e:=u%D
  have ub:u<(p+1)*D:=by rw [Nat.succ_mul];exact cap.trans_lt (Nat.add_lt_add_left less _)
  have idx:j≤p:=by have h: u/D<p+1:=(Nat.div_lt_iff_lt_mul positive).mpr ub;omega
  have small:e<D:=Nat.mod_lt _ positive
  have clock:j*D+e=u:=Nat.div_add_mod' u D
  have before:=repeated rs m j (fun k hk=>more k (hk.trans_le idx))
  have split:run hardware (frame (source rs) (start m)) u=run hardware (frame (source rs) (start (iterateRows rs m j))) e:=by
    rw [←clock,Sequential.run_add,before]
  have span:=reach hardware (frame (source rs) (start (iterateRows rs m j))) e i
  rw [split];rw [head_start] at span
  exact ⟨by omega,by omega⟩

def deposit (rs : List Row) (m : ℤ→Bool):=frame (source rs) (at_ .head (text rs).length 0 false false m)

theorem file_loop (rs : List Row) (m : ℤ→Bool) (p : ℕ) (init:m 0=false)
    (more:∀j<p,iterateRows rs m (j+1) 0=false) (done_:iterateRows rs m (p+1) 0=true):
    let v:=(text rs).length+2;let t:=v+(p*cycleCost rs+ticks rs)
    t≤(p+2)*(3*(text rs).length+2) ∧ Contained hardware (deposit rs m) t (2*cycleCost rs) ∧
    hardware.table.get (code (read (run hardware (deposit rs m) t)))=none ∧
    (run hardware (deposit rs m) t).head 1=0 ∧ ∀z,(run hardware (deposit rs m) t).tape 1 z 0=iterateRows rs m (p+1) z:=by
  let v:=(text rs).length+2;let u:=p*cycleCost rs+ticks rs
  have enter:run hardware (deposit rs m) v=frame (source rs) (start m):=rewind rs false false m init
  obtain ⟨a,b,final_,halt⟩:=last_pass rs m p more done_
  have last:run hardware (deposit rs m) (v+u)=frame (source rs) (at_ .head (text rs).length 0 a b (iterateRows rs m (p+1))):=by
    rw [Sequential.run_add,enter];exact final_
  have cost:=time_bound rs;have small:cycleCost rs≤3*(text rs).length+2:=by unfold cycleCost;omega
  have cost':v+u≤(p+2)*(3*(text rs).length+2):=by
    have scaled:=Nat.mul_le_mul_left p small;dsimp only [v,u];rw [Nat.add_mul];omega
  have used:=space rs m p more
  have before:v≤cycleCost rs:=by dsimp [v,cycleCost];omega
  refine ⟨cost',?_,?_,?_,?_⟩
  · intro z hz i
    by_cases early:z≤v
    · have movement:=reach hardware (deposit rs m) z i
      have origin:0≤(deposit rs m).head i ∧ (deposit rs m).head i≤(v:ℤ):=by
        fin_cases i
        · change 0≤((text rs).length:ℤ) ∧ ((text rs).length:ℤ)≤(v:ℤ);dsimp [v];omega
        · change 0≤(0:ℤ) ∧ (0:ℤ)≤v;omega
      exact ⟨by omega,by omega⟩
    · have part:z=v+(z-v):=by omega
      have end_:z-v≤u:=by omega
      rw [part,Sequential.run_add,enter]
      have h:=used (z-v) end_ i;exact ⟨by omega,by omega⟩
  · rw [last];exact halt
  · rw [last];rfl
  · intro z;rw [last];rfl

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay.file_loop

