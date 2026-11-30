import Paper7.OrdinaryMenuPaddedPopulation
import Paper7.OrdinaryMenuPaddedPrice
import Paper7.OrdinaryMenuPaddedOwners

/-! Both original obstructions on one fixed signed formula. The MAIN
layout reads every padded ordinary incidence, while D retains the old
positive unit at the clause end of its very same split edge. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore
open Filter DefinitionalCNF SourceUnions HeavyWords RouteBias TwoLayouts TwoSchedule CopyCuts
open PhysicalCells TwoPrinted ReceiverHosts OrdinaryPermissions CNFCloning NativeNetwork NativePackets
open scoped Classical BigOperators Topology
attribute [local irreducible] HCPermissions.immutable
variable {N u v k:ℕ} {A:Type} [Fintype A] [DecidableEq A] [Nonempty A]
local instance (N:ℕ):Nonempty (Fin (printedK N)):=Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies N)
variable (root:Fin N) (seed:Pins N→Bool) (g:Layouts u v A root seed) (fix:Fin k→Bool)
abbrev ordinaryWord {N u k:ℕ} {A:Type} (r:Fin N) (s:Pins N→Bool)
    (fixed:Fin k→Bool)
    (labels:Fin (Padded.host (PhysicalCells.F (K:=printedK N) r s) fixed).length→Word u A):
    Ports N→Word u A:=
  Padded.oldOwner (PhysicalCells.F (K:=printedK N) r s) fixed labels
    (inPos (K:=printedK N) r s)
theorem main_full {N u k:ℕ} {A:Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (r:Fin N) (s:Pins N→Bool) (fixed:Fin k→Bool)
    (l:Fin (Padded.host (PhysicalCells.F (K:=printedK N) r s) fixed).length→Word u A)
    (vlabel:Variables r⊕Fin k→Word u A)
    (printing:∀x y,(Fintype.card A^(u+1))^2*
      size (Padded.main (PhysicalCells.F (K:=printedK N) r s) fixed l vlabel) (x,y)≤
        2*lengthSum (Padded.host (PhysicalCells.F (K:=printedK N) r s) fixed))
    (scheduled:2*lengthSum (Padded.host (PhysicalCells.F (K:=printedK N) r s) fixed)=
      PermissionUniversalSchedule.mass (level_ r s))
    (large:2≤N)(enough:200000≤Nat.clog 2 N)(w:Word u A):
    Fintype.card A^(u+1)*size (ordinaryWord r s fixed l) w≤3840*P (N:=N) (K:=printedK N):=by
  have dst:=Padded.main_density (PhysicalCells.F (K:=printedK N) r s) fixed l vlabel
    (inPos (K:=printedK N) r s) printing w
  have count:2*(lengthSum (PhysicalCells.F (K:=printedK N) r s)+k)=
      PermissionUniversalSchedule.mass (level_ r s):=by
    rw [←Padded.literal_count,scheduled]
  exact dst.trans (count.trans_le (padded_population r s large enough))

theorem width_of_owner {H A:Type} [Fintype H] [Nonempty H] [Fintype A] [DecidableEq A] {q C:ℕ} (many:2≤Fintype.card A)
    (x:H→Word q A) (cap:∀w,Fintype.card A^(q+1)*size x w≤C*Fintype.card H):2^(q+1)≤C*Fintype.card H:=by
  let j:=Classical.arbitrary H
  have occupied:0<size x (x j):=Fintype.card_pos_iff.mpr ⟨j,rfl⟩
  exact (Nat.pow_le_pow_left many _).trans ((Nat.le_mul_of_pos_right _ occupied).trans (cap _))

theorem logarithmic {q C:ℕ} (n:2≤N)(bound:2^q≤C*P (N:=N) (K:=printedK N)):
    q≤Nat.clog 2 (4*C+1)+4*Nat.clog 2 N:=by
  apply (Nat.pow_le_pow_iff_right (by decide:1<2)).mp
  have h:=bound.trans (Nat.mul_le_mul_left C (PrintedWidths.population_upper n))
  have c:4*C≤2^Nat.clog 2 (4*C+1):=(Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
  have b:=Nat.pow_le_pow_left (Nat.le_pow_clog (by decide:1<2) N) 4
  calc _≤(4*C)*N^4:=h.trans_eq (by ring)
       _≤(2^Nat.clog 2 (4*C+1))*(2^Nat.clog 2 N)^4:=Nat.mul_le_mul c b
       _=_:=by rw [←pow_mul,←pow_add];congr 1;omega

theorem original:∀ᶠ N:ℕ in atTop,∀(u v k:ℕ)(A:Type)[Fintype A][DecidableEq A][Nonempty A]
    (r:Fin N)(s:Pins N→Bool)(g:Layouts u v A r s)(fix:Fin k→Bool)
    (l:Fin (Padded.host (PhysicalCells.F (K:=printedK N) r s) fix).length→Word u A)(vlabel:Variables r⊕Fin k→Word u A),
    (2*lengthSum (Padded.host (PhysicalCells.F (K:=printedK N) r s) fix)=PermissionUniversalSchedule.mass (level_ r s))→
    (∀x y,(Fintype.card A^(u+1))^2*size (Padded.main (PhysicalCells.F (K:=printedK N) r s) fix l vlabel) (x,y)≤2*lengthSum (Padded.host (PhysicalCells.F (K:=printedK N) r s) fix))→
    5120≤Fintype.card A→ar r s=2*(v+1)→Collision g 3→
    ∃z:Choice (fit N) (ordinaryWord r s fix l) (appendixOwner g) (margins N 3840),
      Prices z r ∧ (∀q:Coordinates u v,N≤30720000*margins N 3840 q*(3840*width q).sqrt) ∧
      (∀b:Fin (N/6)→Bool→Bool,models r (WordRestriction.assignment (SixPorts.source (fit N) z.labels z.copies) b)=
        ∏i,((b i false).toNat+(b i true).toNat)):=by
  filter_upwards [eventual_ample 100 3,eventual_funds 3840 40,Filter.eventually_ge_atTop 12,
    MainSparse.clog_atTop.eventually (Filter.eventually_ge_atTop 101000000)] with N domain funds large logs
  intro u v k A ia ib ic r s g fix l vlabel scheduled printing labels order collision
  let p:=P (N:=N) (K:=printedK N)
  letI:Nonempty (Ports N):=Fintype.card_pos_iff.mp (old_positive (N:=N) (by omega))
  have main_:=main_full r s fix l vlabel printing scheduled (by omega) (by omega)
  have d:cellCount v=64^(2*ar r s):=by simp only [cellCount,DWord,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,order,←pow_add];congr 1;omega
  have ample_:20000*(cellCount v)^2*3≤wires r s:=by rw [d];exact domain r s
  have app:=d_nineteen g (by omega) logs 3 ample_ collision
  have lbound:=logarithmic (N:=N) (C:=3840) (by omega) (width_of_owner (by omega:2≤Fintype.card A) _ main_)
  have ab:∀w,Fintype.card (Fin 64)^(v+1)*size (appendixOwner g) w≤19*p:=by intro w;rw [Fintype.card_fin];exact app w
  have rbound:=logarithmic (N:=N) (C:=19) (by omega) (width_of_owner (by decide:2≤Fintype.card (Fin 64)) _ ab)
  have Q:Fintype.card (Coordinates u v)≤40*Nat.clog 2 N:=by
    simp only [Coordinates,Fintype.card_sum,Fintype.card_fin]
    have c : Nat.clog 2 (4*3840+1) ≤ 16 :=
      (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr (by decide)
    have c' : Nat.clog 2 (4*19+1) ≤ 7 :=
      (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr (by decide)
    omega
  obtain ⟨z,price,margin_⟩:=cuts_price (CM:=3840) (CD:=19) r _ _ main_ ab (by omega) (by decide) (by decide) large (funds _ Q)
  exact ⟨z,price,margin_,fun b=>SixSwitch.ordinary (SixPorts.rep (fit N) z.labels z.copies) r (by omega) (fit N) z.labels b⟩
end Paper7.OrdinaryMenuCore
#print axioms Paper7.OrdinaryMenuCore.original
