import Paper7.NativeBarrierPopulation
import Paper7.NativeBarrierCapacity
import Paper7.NativeGraphPacketDensity
import Paper7.MainLayoutAverage

namespace Paper7.NativeBarrierGeometry
open NativeBarrier NativeBarrierHost NativeNetwork
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {R:Type} [CommRing R] (h k:ℕ) (large:4≤h)
variable (γ:SourceSeats.Word (k+1) 64) (b:Ports h→Bool)
local notation "N"=>Netw γ (reserve h large) b (NativeBarrier.table R h)

noncomputable def tags (e:(N).E):SourceSeats.Cell (k+1) 64:=
  (rowWord γ (reserve h large) ((N).left e),colWord γ (reserve h large) ((N).right e))

theorem class_count (ex:k+1=exponent h):Fintype.card (SourceSeats.Cell (k+1) 64)=classes h:=by
  simp only [SourceSeats.Cell,SourceSeats.Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,classes,←ex]
  rw [two_mul,pow_add (64:ℕ) (k+1) (k+1)]

theorem zero_energy (ex:k+1=exponent h):MainAverage.energy (tags (R:=R) h k large γ b)=0:=by
  have cc:=class_count h k ex
  have positive:classes h≠0:=by unfold classes;positivity
  unfold MainAverage.energy
  apply Finset.sum_eq_zero
  intro c _
  rw [MainAverage.mass_card]
  dsimp only [tags]
  rw [class_height (R:=R) h k ex large γ b c,host_mass h k ex large γ b,cc]
  rw [mass,Nat.cast_mul,mul_div_cancel_left₀ _ (by exact_mod_cast positive)]
  simp

noncomputable def indexed:Fin (Fintype.card (N).E)→SourceSeats.Cell (k+1) 64:=
  tags (R:=R) h k large γ b∘(Fintype.equivFin (N).E).symm

theorem actual_load (ex:k+1=exponent h) (c:SourceSeats.Cell (k+1) 64):
    NativePhysicalSlots.Packing.load (indexed (R:=R) h k large γ b) c=height h:=by
  rw [←Fintype.card_fin (NativePhysicalSlots.Packing.load ..),
    ←Fintype.card_congr (NativePhysicalSlots.Packing.fiber (indexed (R:=R) h k large γ b) c)]
  let eq:{i:Fin (Fintype.card (N).E)//indexed (R:=R) h k large γ b i=c}≃
      {e:(N).E//tags (R:=R) h k large γ b e=c}:=
    Equiv.subtypeEquiv (Fintype.equivFin (N).E).symm (fun _=>Iff.rfl)
  exact (Fintype.card_congr eq).trans (class_height h k ex large γ b c)

theorem actual_peak (ex:k+1=exponent h):
    NativePhysicalSlots.Packing.peak (indexed (R:=R) h k large γ b)=height h:=by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro i _
    exact (actual_load h k large γ b ex _).le
  · have le_:=Finset.le_sup (f:=fun i=>NativePhysicalSlots.Packing.load (indexed (R:=R) h k large γ b)
        ((NativePhysicalSlots.Packing.number (k+1)).symm i))
        (Finset.mem_univ (NativePhysicalSlots.Packing.number (k+1) (γ,γ)))
    dsimp only at le_
    rwa [actual_load (R:=R) h k large γ b ex] at le_

theorem actual_copies (ex:k+1=exponent h):
    NativePhysicalSlots.Packing.copies (indexed (R:=R) h k large γ b)=copies h:=by
  unfold NativePhysicalSlots.Packing.copies
  rw [actual_peak h k large γ b ex]
  rw [height,packet,←ex]
  exact smul_ceilDiv (Nat.two_pow_pos (k+1)) (copies h)

theorem rounded_max (ex:k+1=exponent h):
    NativePhysicalSlots.Packing.copies (indexed (R:=R) h k large γ b)*2^(k+1)=height h:=by
  rw [actual_copies h k large γ b ex,ex]
  exact Nat.mul_comm _ _

end Paper7.NativeBarrierGeometry
#print axioms Paper7.NativeBarrierGeometry.zero_energy
#print axioms Paper7.NativeBarrierGeometry.rounded_max
