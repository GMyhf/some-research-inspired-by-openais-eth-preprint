import Paper7.DegreeThreeSequenceState

/-! Explicit polynomial bounds for the full physical state, including
all rectangular endpoint banks and every remaining query byte. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian
open NativeDfsControl NativeDfsControl.Files
open PermissionBridgeOrdinary

namespace PhysicalGraph
theorem raw_bytes (G:PhysicalGraph):
    G.raw.length=2*G.N+4*G.M+2*G.L+4*(G.M*G.N)+G.L*G.M+6:=by
  simp only [raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,
    table_size,PhysicalBank.raw]
  ring

theorem raw_fields (G:PhysicalGraph):G.N≤G.raw.length ∧ G.M≤G.raw.length ∧ G.L≤G.raw.length:=by
  rw [raw_bytes]
  omega

theorem raw_bound (G:PhysicalGraph):G.raw.length≤20*(G.N+G.M+G.L+1)^2:=by
  let s:=G.N+G.M+G.L+1
  have hn:G.N≤s:=by dsimp [s];omega
  have hm:G.M≤s:=by dsimp [s];omega
  have hl:G.L≤s:=by dsimp [s];omega
  have hs:1≤s:=by dsimp [s];omega
  have square:s≤s^2:=by nlinarith
  have hmn:G.M*G.N≤s^2:=by simpa only [pow_two] using Nat.mul_le_mul hm hn
  have hlm:G.L*G.M≤s^2:=by simpa only [pow_two] using Nat.mul_le_mul hl hm
  rw [raw_bytes]
  change _≤20*s^2
  nlinarith

end PhysicalGraph
namespace Sequence
open scoped Classical

theorem requests_lower {l:ℕ} (ps:List (Wired.Pair (Fin l))):ps.length≤(requests ps).length:=by
  induction ps with
  | nil=>simp [requests]
  | cons p ps ih=>
    simp only [requests,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,List.length_cons]
    omega

theorem requests_upper {l:ℕ} (ps:List (Wired.Pair (Fin l))):
    (requests ps).length≤(6*l+3)*ps.length:=by
  induction ps with
  | nil=>simp [requests]
  | cons p ps ih=>
    have a:=p.val.1.isLt
    have b:=p.val.2.isLt
    simp only [requests,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,List.length_cons]
    nlinarith

namespace State
theorem raw_bounds (p:State):
    p.G.N≤p.raw.length ∧ p.G.M≤p.raw.length ∧ p.G.L≤p.raw.length ∧ p.pending.length≤p.raw.length:=by
  have h:=p.G.raw_fields
  have q:=requests_lower p.pending
  simp only [raw,NativeDfsLeaf.Product.pair_size]
  omega

theorem state_bound (p:State) (k:ℕ) (bound:k≤p.pending.length+1):
    (run p k).raw.length≤30000*(p.raw.length+1)^2:=by
  let a:=p.raw.length+1
  have ha:1≤a:=by dsimp [a];omega
  have initial:=raw_bounds p
  have sizes:=run_sizes p k
  have n:(run p k).G.N≤9*a:=by dsimp [a];omega
  have m:(run p k).G.M≤15*a:=by dsimp [a];omega
  have l:(run p k).G.L≤a:=by dsimp [a];omega
  have r:(run p k).pending.length≤a:=by dsimp [a];omega
  have input:(run p k).G.N+(run p k).G.M+(run p k).G.L+1≤26*a:=by omega
  have sq:((run p k).G.N+(run p k).G.M+(run p k).G.L+1)^2≤(26*a)^2:=Nat.pow_le_pow_left input 2
  have g:=(run p k).G.raw_bound
  have q:=requests_upper (run p k).pending
  have prod:(6*(run p k).G.L+3)*(run p k).pending.length≤(9*a)*a:=by
    apply Nat.mul_le_mul _ r
    omega
  have sqpos:0≤a^2:=Nat.zero_le _
  rw [raw,NativeDfsLeaf.Product.pair_size]
  change _≤30000*a^2
  nlinarith

end State
end Sequence
end Paper7.DegreeThreeHamiltonian
#print axioms Paper7.DegreeThreeHamiltonian.Sequence.State.state_bound
