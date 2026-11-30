import Paper7.OrdinaryMenuOrderedJoint
import Paper7.OrdinaryMenuPaddedOwnedSchedule

/-! Discharge the padding schedule on the actual chronological source.
Every fresh sign is the prescribed sign of its own real unit component.
The full MAIN/D restriction is therefore available on this completion. -/
set_option maxHeartbeats 1400000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedCompletion
open DefinitionalCNF CNFCloning OrdinaryPermissions SourceFormula SourceSeats
open OrdinaryMenuCore OrdinaryMenuCore.Padded OrderedExtents OrderedJoint
open SourceUnions HeavyWords RouteBias TwoPrinted Filter
open NativeDfsControl NativeDfsControl.Files CircuitLanguages
open CircuitLanguages.Preparation ReductionLanguages
open scoped Classical Topology BigOperators
attribute [local irreducible] OrderedExtents.Input.F
local instance (p : OrderedExtents.Input) : Nonempty (Fin p.k) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies p.N)

theorem actual_nodes (p : OrderedExtents.Input) : OwnedSchedule.nodes p.F=p.records := by
  simp only [OwnedSchedule.nodes,Nodes,Fintype.card_sum,Fintype.card_fin,
    OrderedExtents.Input.records]

theorem actual_level (p : OrderedExtents.Input) : OwnedSchedule.level p.F=p.level := by
  rw [OwnedSchedule.level_depth,actual_nodes]
  rfl

theorem actual_arity (p : OrderedExtents.Input) : OwnedSchedule.arity p.F=p.ar := by
  unfold OwnedSchedule.arity SourceSchedule.bits
  rw [actual_level]
  rfl

def oldRow (p : OrderedExtents.Input) :=
  NamedD.oldLabel p.F (Order.fin p.n) (places p) (OwnedSchedule.arity p.F)
def oldCol (p : OrderedExtents.Input) :=
  NamedD.subdivisionLabel p.F (Order.fin p.n) (places p) (OwnedSchedule.arity p.F)
abbrev Extra (p : OrderedExtents.Input) :=
  Additional (h:=OrdinaryMenu.batches (OwnedSchedule.level p.F) (OwnedSchedule.arity p.F))
    p.F (oldRow p) (oldCol p)

def fixedSigns (p : OrderedExtents.Input) {k : ℕ} (name : Fin k ≃ Extra p) : Fin k → Bool :=
  fixed p.F (oldRow p) (oldCol p) name

variable (p : OrderedExtents.Input) {k : ℕ} (name : Fin k ≃ Extra p)

theorem complete_mass (large : 2≤p.N)
    (logs : SourceSchedule.cutoff 3≤Nat.clog 2 p.N) :
    2*lengthSum (host p.F (fixedSigns p name))=PermissionUniversalSchedule.mass p.level := by
  rw [←actual_level]
  exact OwnedSchedule.completion_schedule p.F (Order.fin p.n) (places p) name
    (OrderedD.degrees p) p.ready.2.1 (by rw [actual_level];exact logs.trans (p.lower_clock large))

theorem complete_clock (large : 2≤p.N)
    (logs : SourceSchedule.cutoff 3≤Nat.clog 2 p.N) :
    Nat.clog 2 (Fintype.card (Nodes (host p.F (fixedSigns p name))))=p.level := by
  rw [←actual_level]
  exact OwnedSchedule.completion_clock p.F (Order.fin p.n) (places p) name
    (OrderedD.degrees p) p.ready.2.1 (by rw [actual_level];exact logs.trans (p.lower_clock large))

theorem complete_word (large : 2≤p.N)
    (logs : SourceSchedule.cutoff 3≤Nat.clog 2 p.N) :
    (64^(p.level/131072))^4000≤Fintype.card (Nodes (host p.F (fixedSigns p name))) := by
  rw [←actual_level]
  exact OwnedSchedule.completion_word_bound p.F (Order.fin p.n) (places p) name
    (OrderedD.degrees p) p.ready.2.1 (by rw [actual_level];exact logs.trans (p.lower_clock large))

theorem complete_count (x : CopyCuts.Port p.N p.k → Bool) :
    OrderedCount.answer p (fixedSigns p name) x=CopyCuts.countCNF (0:Fin p.N) x :=
  OrderedCount.count p (fixedSigns p name) x

theorem printed_complete : ∃D : Decider,∃o : Fin D.k,∃A e n₀ : ℕ,
    ∀p : OrderedExtents.Input,n₀≤p.N→∀(k : ℕ)(name : Fin k ≃ Extra p),
    let fixed:=fixedSigns p name
    let n:=OrderedMain.names p k
    2*lengthSum (host p.F fixed)=PermissionUniversalSchedule.mass p.level ∧
    Nat.clog 2 (Fintype.card (Nodes (host p.F fixed)))=p.level ∧
    (64^(p.level/131072))^4000≤Fintype.card (Nodes (host p.F fixed)) ∧
    ∃(sites : 0<(ids p.F fixed).n)(groups : 0<mainGroups n),
    let q:=OrderedMain.request p fixed sites groups
    ∃t≤A*(q.raw.length+1)^e,
      FileCall.Returns D o (Fields.word q.raw) (Fields.word q.directory) t (A*(q.raw.length+1)^e) ∧
      ∃z : TwoLayouts.Choice (TwoPrinted.fit p.N) (OrderedMain.owner p fixed sites groups) (appendixOwner p)
        (margins p.N 3840),
        CountPrices (OrderedCount.answer p fixed) z ∧
        Fintype.card (Coordinates (mainCoordinates n-1) (depthIndex p))≤40*Nat.clog 2 p.N ∧
        (∀c : Coordinates (mainCoordinates n-1) (depthIndex p),
          p.N≤30720000*margins p.N 3840 c*(3840*RouteBias.width c).sqrt) ∧
        ∀b : Fin (p.N/6)→Bool→Bool,
          OrderedCount.answer p fixed
            (WordRestriction.assignment (SixPorts.source (TwoPrinted.fit p.N) z.labels z.copies) b)=
            ∏i,((b i false).toNat+(b i true).toNat) := by
  obtain ⟨D,o,A,e,m₀,run⟩ := printed_joint
  obtain ⟨s₀,largeLogs⟩ := eventually_atTop.mp
    (MainSparse.clog_atTop.eventually (eventually_ge_atTop (SourceSchedule.cutoff 3)))
  refine ⟨D,o,A,e,max 2 (max m₀ s₀),?_⟩
  intro p large k name fixed n
  have two : 2≤p.N := by omega
  have logs : SourceSchedule.cutoff 3≤Nat.clog 2 p.N := largeLogs _ (by omega)
  have schedule := complete_mass p name two logs
  refine ⟨schedule,complete_clock p name two logs,complete_word p name two logs,?_⟩
  exact run p (by omega) k fixed schedule

end Paper7.OrdinaryMenuPublic.OrderedCompletion
#print axioms Paper7.OrdinaryMenuPublic.OrderedCompletion.complete_mass
#print axioms Paper7.OrdinaryMenuPublic.OrderedCompletion.complete_clock
#print axioms Paper7.OrdinaryMenuPublic.OrderedCompletion.complete_word
#print axioms Paper7.OrdinaryMenuPublic.OrderedCompletion.printed_complete
