import Paper7.OrdinaryMenuPaddedDSource
import Paper7.OrdinaryMenuPaddedPopulation
import Paper7.OrdinaryMenuPublicChart
import Paper7.AlgebraRealMenu

/-! The same ordinal-matched physical packing determines both the number
of fresh signed units and the actual root size used by the two routes. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded
open DefinitionalCNF CNFCloning OrdinaryPermissions PhysicalCells TwoPrinted
open OrdinaryMenuPublic SourceFormula SourceFilling SourceSeats SourceHost
open SourceUnions
open NativeNetwork NativePackets PermissionUniversalSchedule Filter
open scoped Classical Topology
attribute [local irreducible] HCPermissions.immutable NamedD.oldLabel NamedD.subdivisionLabel host

theorem public_schedule {X:Type} [Fintype X] {a L k:ℕ}
    (F:CNF X) (l:Nodes F→SourceSeats.Word a 64) (c:Position F→SourceSeats.Word a 64)
    (T:OrdinaryMenu.Tensors (sideOwner F) ℤ) (positions:Order (Position F))
    (ha:0<a) (order:15*a+4≤L)
    (fit:∀r s,adjust (oldLoad (sideOwner F) l c r s)≤
      height a (OrdinaryMenu.baselineQuarter a (OrdinaryMenu.batches L a)))
    (name:Fin k≃Additional (h:=OrdinaryMenu.batches L a) F l c):
    2*lengthSum (host F (fixed F l c name))=mass L:=by
  let P:=OrdinaryMenuPublic.packed (h:=OrdinaryMenu.batches L a) (sideOwner F) l c T positions ha fit
  rw [literal_wires F l c T name P]
  exact OrdinaryMenu.printed_wires L a order ha

theorem common_split_scale (N S:ℕ) (positive:0<S) (room:128*S≤N):
    N≤256*S*(N/(128*S)):=by
  have denom:0<128*S:=Nat.mul_pos (by decide) positive
  have live:1≤N/(128*S):=(Nat.le_div_iff_mul_le denom).mpr (by simpa using room)
  have high:=Nat.lt_mul_div_succ N denom
  calc N≤(128*S)*(N/(128*S)+1):=high.le
       _≤(128*S)*(2*(N/(128*S))):=Nat.mul_le_mul_left _ (by omega)
       _=256*S*(N/(128*S)):=by ring

theorem retained_source_word (s L u:ℕ) (positive:1<s)
    (clock:Nat.clog 2 s=L) (order:u=L/131072):
    (64^u)^4000≤s:=by
  have lp:0<L:=clock ▸ Nat.clog_pos (by decide) positive
  have exponent:24000*u≤L-1:=by rw [order];omega
  have power:(64^u)^4000=(2:ℕ)^(24000*u):=by
    rw [show 64=(2:ℕ)^6 from rfl,←pow_mul,←pow_mul]
    congr 1;omega
  have lower:2^(L-1)<s:=by rw [←clock];exact Nat.pow_pred_clog_lt_self (by decide) positive
  rw [power]
  exact (Nat.pow_le_pow_right (by decide) exponent).trans lower.le

theorem levels_eventually:∀ᶠ N:ℕ in atTop,∀(root:Fin N)(seed:Pins N→Bool),
    SourceSchedule.cutoff 3≤level_ root seed ∧ 0<ar root seed ∧
      15*ar root seed+4≤level_ root seed:=by
  filter_upwards [eventually_ge_atTop 2,
    MainSparse.clog_atTop.eventually (eventually_ge_atTop (SourceSchedule.cutoff 3))]
    with N large logs
  intro root seed
  have names:N≤Fintype.card (Variables root):=core_names_large root large (PrintedWidths.positive_copies N)
  have total:Fintype.card (Variables root)≤s₀ root seed:=by
    change Fintype.card (Variables root)≤Fintype.card (Nodes (F root seed))
    simp only [Nodes,Fintype.card_sum,Fintype.card_fin]
    change Fintype.card (Variables root)≤Fintype.card (Variables root)+(F root seed).length
    exact Nat.le_add_right ..
  have clock:Nat.clog 2 N≤level_ root seed:=Nat.clog_mono_right _
    (show N≤64*(s₀ root seed+2*lengthSum (F root seed)+2) by omega)
  have big:=logs.trans clock
  refine ⟨big,?_,?_⟩ <;> unfold SourceSchedule.cutoff at big <;> unfold ar <;> omega

variable {N:ℕ} (root:Fin N) (seed:Pins N→Bool)
  (names:Order (Variables root)) (positions:Order (Position (F root seed)))
local notation "F₀" => PhysicalCells.F (K:=printedK N) root seed
local notation "a" => ar root seed
local notation "L" => level_ root seed
local notation "row" => NamedD.oldLabel F₀ names positions a
local notation "col" => NamedD.subdivisionLabel F₀ names positions a

theorem original_clock {k:ℕ} (fixed:Fin k→Bool)
    (scheduled:2*lengthSum (host F₀ fixed)=mass L):
    Nat.clog 2 (Fintype.card (Nodes (host F₀ fixed)))=L:=by
  have nodes:Fintype.card (Nodes (host F₀ fixed))=s₀ root seed+2*k:=by
    simp only [Nodes,Fintype.card_sum,Fintype.card_fin,rows,s₀]
    omega
  have balance:Fintype.card (Nodes (host F₀ fixed))+2*lengthSum F₀=mass L+s₀ root seed:=by
    rw [literal_count] at scheduled
    omega
  exact SourceSchedule.original_size (s₀ root seed) (2*lengthSum F₀) _ balance

theorem old_count (r s:SourceSeats.Word a 64):
    size (NamedD.fullCell F₀ names positions a) (r,s)=oldLoad (sideOwner F₀) row col r s:=by
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun _=>Prod.ext_iff)

theorem actual_capacity (big:SourceSchedule.cutoff 3≤L):∀r s,
    adjust (oldLoad (sideOwner F₀) row col r s)≤
      height a (OrdinaryMenu.baselineQuarter a (OrdinaryMenu.batches L a)):=by
  let M:=wires root seed
  have levelEq:SourceSchedule.level (s₀ root seed) M=L:=by
    simp only [SourceSchedule.level,level_,PermissionUniversalSchedule.depth,
      PermissionUniversalSchedule.input,M,Fintype.card_prod,Fintype.card_bool,
      PhysicalCells.positions,Nat.mul_comm]
  have high:SourceSchedule.cutoff 3≤SourceSchedule.level (s₀ root seed) M:=levelEq ▸ big
  have density:=SourceSchedule.density high
  have sparse:=SourceSchedule.sparse high
  rw [levelEq] at density sparse
  have card:Fintype.card ((Fin a→Fin 64)×(Fin a→Fin 64))=SourceSchedule.classes L:=by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,SourceSchedule.classes,
      SourceSchedule.bits,ar,←pow_add]
    congr 1;omega
  have ha:0<a ∧ 15*a+4≤L:=by unfold SourceSchedule.cutoff at big;unfold ar;omega
  have split:SourceSchedule.height L=
      2*height a (OrdinaryMenu.baselineQuarter a (OrdinaryMenu.batches L a)):=by
    have exponent:L-4-13*a=1+((L-(15*a+4))+(2*a-1)):=by omega
    change 3*2^(L-4-13*a)*4*2^a=2*((3*2^(L-(15*a+4))*2^(2*a-1))*4*2^a)
    rw [exponent,pow_add,pow_add]
    ring
  intro r s
  have collision:=NamedD.collision F₀ names positions a (core_degree root seed) (core_width root seed) (r,s)
  rw [old_count root seed names positions r s,card] at collision
  have one:=SourceLabels.small_class (show 0<SourceSchedule.classes L by unfold SourceSchedule.classes;positivity)
    collision density sparse
  rw [split] at one
  unfold adjust
  split <;>omega

/-- Every fresh variable is precisely a baseline filler or marked unit
of the ordinal-matched public packing. Its fixed sign is the original
component's polarity. -/
theorem completion_schedule {N k:ℕ} (r:Fin N) (s:Pins N→Bool)
    (varNames:Order (Variables r))
    (pos:Order (Position (PhysicalCells.F (K:=printedK N) r s)))
    (name:Fin k≃Additional (h:=OrdinaryMenu.batches (level_ r s) (ar r s))
      (PhysicalCells.F (K:=printedK N) r s)
      (NamedD.oldLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s))
      (NamedD.subdivisionLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s)))
    (big:SourceSchedule.cutoff 3≤level_ r s):
    2*lengthSum (host (PhysicalCells.F (K:=printedK N) r s) (fixed (PhysicalCells.F (K:=printedK N) r s)
        (NamedD.oldLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s))
        (NamedD.subdivisionLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s)) name))=mass (level_ r s):=by
  have order:0<ar r s ∧ 15*ar r s+4≤level_ r s:=by
    unfold SourceSchedule.cutoff at big
    unfold ar
    omega
  exact public_schedule (PhysicalCells.F (K:=printedK N) r s)
    (NamedD.oldLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s))
    (NamedD.subdivisionLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s))
    (fun _ _=>0) pos order.1 order.2 (actual_capacity r s varNames pos big) name

theorem completion_clock {N k:ℕ} (r:Fin N) (s:Pins N→Bool)
    (varNames:Order (Variables r))
    (pos:Order (Position (PhysicalCells.F (K:=printedK N) r s)))
    (name:Fin k≃Additional (h:=OrdinaryMenu.batches (level_ r s) (ar r s))
      (PhysicalCells.F (K:=printedK N) r s)
      (NamedD.oldLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s))
      (NamedD.subdivisionLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s)))
    (big:SourceSchedule.cutoff 3≤level_ r s):
    Nat.clog 2 (Fintype.card (Nodes (host (PhysicalCells.F (K:=printedK N) r s) (fixed (PhysicalCells.F (K:=printedK N) r s)
        (NamedD.oldLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s))
        (NamedD.subdivisionLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s)) name))))=level_ r s:=
  original_clock r s (fixed (PhysicalCells.F (K:=printedK N) r s)
        (NamedD.oldLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s))
        (NamedD.subdivisionLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s)) name) (completion_schedule r s varNames pos name big)

theorem completion_word_bound {N k:ℕ} (r:Fin N) (s:Pins N→Bool)
    (varNames:Order (Variables r))
    (pos:Order (Position (PhysicalCells.F (K:=printedK N) r s)))
    (name:Fin k≃Additional (h:=OrdinaryMenu.batches (level_ r s) (ar r s))
      (PhysicalCells.F (K:=printedK N) r s)
      (NamedD.oldLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s))
      (NamedD.subdivisionLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s)))
    (big:SourceSchedule.cutoff 3≤level_ r s) (large:2≤N):
    (64^((level_ r s)/131072))^4000≤Fintype.card (Nodes (host (PhysicalCells.F (K:=printedK N) r s) (fixed (PhysicalCells.F (K:=printedK N) r s)
        (NamedD.oldLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s))
        (NamedD.subdivisionLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s)) name))):=by
  have old:N≤Fintype.card (Variables r):=
    core_names_large r large (PrintedWidths.positive_copies N)
  simp only [Variables] at old
  have positive:1<Fintype.card (Nodes (host (PhysicalCells.F (K:=printedK N) r s) (fixed (PhysicalCells.F (K:=printedK N) r s)
        (NamedD.oldLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s))
        (NamedD.subdivisionLabel (PhysicalCells.F (K:=printedK N) r s) varNames pos (ar r s)) name))):=by
    simp only [Nodes,Fintype.card_sum,Fintype.card_fin]
    omega
  exact retained_source_word _ (level_ r s) ((level_ r s)/131072) positive
    (completion_clock r s varNames pos name big) rfl

end Paper7.OrdinaryMenuCore.Padded
#print axioms Paper7.OrdinaryMenuCore.Padded.public_schedule
#print axioms Paper7.OrdinaryMenuCore.Padded.actual_capacity
#print axioms Paper7.OrdinaryMenuCore.Padded.completion_clock
#print axioms Paper7.OrdinaryMenuCore.Padded.completion_word_bound
