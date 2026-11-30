import Paper7.AlgebraPermissionPeakBudget

/-! A uniform physical imbalance on every cut of the two actual printed
layouts. This bound follows from their measured loads and collisions. -/
namespace Paper7.PermissionPeakGeometry
open Finset CopyCuts TwoPrinted TwoLayouts RouteBias ReceiverPhysical MainAverage PhysicalCells HCPermissions
open DefinitionalCNF CNFCloning OrdinaryPermissions
open Filter
open scoped Classical Topology BigOperators
variable {N u v:ℕ} {A:Type} [Fintype A] [DecidableEq A] [Nonempty A] {root:Fin N} {seed:Pins N→Bool}
  (g:Layouts u v A root seed)
local instance (N:ℕ):Nonempty (Fin (printedK N)):=Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies N)

omit [Nonempty A] in
theorem widths (main:MainLoad g) (many:22≤Fintype.card A) (Δ:ℕ) (room:2*(cellCount v)^2*Δ≤wires root seed)
    (collision:Collision g Δ) (ready:Ready N) (q:Coordinates u v):(RouteBias.width q).sqrt≤12*Nat.clog 2 N:=by
  have large:2≤N:=by have:=ready.2.1;omega
  have arc:0<Fintype.card (Edge N):=by rw [edge_card];exact Nat.mul_pos (by omega) (by omega)
  letI:=Fintype.card_pos_iff.mp arc
  letI:Nonempty (Position (Host root seed)):=⟨PhysicalCells.inPos root seed (Classical.arbitrary _)⟩
  have dense:2*lengthSum (Host root seed)≤19*PhysicalCells.P (N:=N) (K:=printedK N):=printed_density root seed ready.1
  have mw:=PrintedWidths.occupied_width (by omega:2≤Fintype.card A) (mainCell g) main
  have dw:=PrintedWidths.occupied_width (A:=Fin 64) (M:=wires root seed) (by decide) (liveCell g)
    (by simpa only [Fintype.card_fin] using live_load g Δ room collision)
  have ml:=PrintedWidths.log_width large (w:=u+1) (mw.trans (by omega))
  have w:wires root seed=lengthSum (Host root seed)*2:=by rw [wires,Fintype.card_prod,Fintype.card_bool,PhysicalCells.positions]
  have dl:=PrintedWidths.log_width large (w:=v+1) (dw.trans (by rw [w];omega))
  have hi:=Nat.clog_pos (by decide:1<2) large
  apply (Nat.sqrt_le_self _).trans;cases q <;> simp only [RouteBias.width,Sum.elim_inl,Sum.elim_inr] <;> omega

noncomputable def minimum (N u v:ℕ):ℕ:=
  let T:=univ.image (gap N:Coordinates u v→ℕ)
  T.min' (univ_nonempty.image _)

theorem lower (N:ℕ) (q:Coordinates u v):minimum N u v≤gap N q:=min'_le _ _ (mem_image_of_mem _ (mem_univ q))

omit [Nonempty A] in
theorem bottleneck (main:MainLoad g) (many:22≤Fintype.card A) (Δ:ℕ) (room:2*(cellCount v)^2*Δ≤wires root seed)
    (collision:Collision g Δ) (ready:Ready N) (geom:∀q:Coordinates u v,N≤30720000*gap N q*(RouteBias.width q).sqrt):
    N≤368640000*minimum N u v*Nat.clog 2 N:=by
  let T:=univ.image (gap N:Coordinates u v→ℕ)
  have hm:minimum N u v∈T:=min'_mem T (univ_nonempty.image _)
  obtain ⟨q,_,eq_⟩:=mem_image.mp hm
  calc N≤30720000*gap N q*(RouteBias.width q).sqrt:=geom q
       _≤30720000*gap N q*(12*Nat.clog 2 N):=Nat.mul_le_mul_left _ (widths g main many Δ room collision ready q)
       _=_:=by rw [eq_];ring

#print axioms widths
#print axioms lower
#print axioms bottleneck
end Paper7.PermissionPeakGeometry
