import OriginalRankTannerInner06
import ClauseTannerTariff

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpETH.GeneralSender.TannerZip.Chunks (Input)
open ETHSharpOuter.PhysicalGreedy

private theorem frame_len (s : Input) (j : Nat) (hl : j<s.count) :
    (s.frameRow j).length=2*s.width+1 := by
  have room := s.room
  have p := Nat.mul_le_mul_right s.width (Nat.succ_le_of_lt hl)
  rw [Nat.succ_mul] at p
  have remain : s.width≤(s.raw.drop (j*s.width)).length := by
    rw [List.length_drop]
    omega
  have plen (a b : Word) : (pair a b).length=2*a.length+1+b.length :=
    SharpUpper.Canonical.pair_length a b
  change (pair ((s.raw.drop (j*s.width)).take s.width) []).length = _
  rw [plen,List.length_take,min_eq_left remain,List.length_nil,Nat.add_zero]

/-- Exact retained matrix row-bank wire length, including zero-width
rows. Independent of matrix rank and of all physical Boolean entries. -/
theorem packed_rows_length (s : Input) : s.out.length=s.count*(2*s.width+1) := by
  unfold Input.out
  rw [List.length_flatMap]
  have eq : (List.range s.count).map (fun j=>(s.frameRow j).length) =
      (List.range s.count).map (fun _=>2*s.width+1) := by
    exact List.map_congr_left (fun j h=>frame_len s j (List.mem_range.mp h))
  rw [eq,List.map_const',List.length_range,List.sum_replicate_nat]

theorem inner_context_length (s : InnerSeed) :
    s.context.length=2*s.threshold+1+s.matrix.count*(2*s.matrix.width+1) := by
  have plen (a b : Word) : (pair a b).length=2*a.length+1+b.length :=
    SharpUpper.Canonical.pair_length a b
  rw [InnerSeed.context,plen,packed_rows_length]
  simp [tally]

/-- Exact measured actual point request size has no dependence on
semantic verdicts or integer candidate rank. -/
theorem inner_request_length (s : PackedInner) (j : Nat) :
    (render s.state.rw 2 s.state.limit s.state.body (acceptScore s.state.bad) 2 j).request.length =
      4*(s.seed.matrix.width+1)+
      (2*s.seed.threshold+1+s.seed.matrix.count*(2*s.seed.matrix.width+1))+2 := by
  rw [rank_request_length]
  change 4*(s.seed.matrix.width+1)+s.seed.context.length+2 = _
  rw [inner_context_length]

#print axioms packed_rows_length
#print axioms inner_context_length
#print axioms inner_request_length
end SharpETH.GeneralSender.ClauseBank
