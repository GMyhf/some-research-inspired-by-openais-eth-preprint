import Paper7.OrdinaryMenuOrderedMain
import Paper7.OrdinaryMenuOrderedCount
import Paper7.OrdinaryMenuPaddedDLayouts

/-! Both routes on the same chronological CNF with the very same fixed
unit extension. The MAIN printer and the D chooser determine the owner
maps; the source restriction is selected only after those maps are fixed. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedJoint
open DefinitionalCNF CNFCloning OrdinaryPermissions PhysicalCells CopyCuts
open OrdinaryMenuCore OrdinaryMenuCore.Padded OrderedExtents OrderedMain
open SourceUnions HeavyWords RouteBias TwoLayouts TwoPrinted Filter
open NativeDfsControl NativeDfsControl.Files CircuitLanguages
open CircuitLanguages.Preparation ReductionLanguages
open scoped Classical Topology BigOperators
attribute [local irreducible] OrderedExtents.Input.F
local instance (p : OrderedExtents.Input) : Nonempty (Fin p.k) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies p.N)

def places (p : OrderedExtents.Input) : Order (Position p.F) :=
  (Order.fin p.F.length).sig (fun c => Order.fin p.F[c].length)
def depthIndex (p : OrderedExtents.Input) := p.level/131072-1
def appendixOwner (p : OrderedExtents.Input) : Ports p.N → Word (depthIndex p) (Fin 64) :=
  OrderedD.owner p (places p) (depthIndex p) (retainedOrder (depthIndex p))

theorem arity (p : OrderedExtents.Input) (large : 2≤p.N)
    (logs : 101000000≤Nat.clog 2 p.N) : p.ar=2*(depthIndex p+1) := by
  have h := p.lower_clock large
  unfold OrderedExtents.Input.ar depthIndex
  omega

theorem appendix_density (p : OrderedExtents.Input) (large : 2≤p.N)
    (logs : 101000000≤Nat.clog 2 p.N) (z : Word (depthIndex p) (Fin 64)) :
    64^(depthIndex p+1)*size (appendixOwner p) z≤19*P (N:=p.N) (K:=p.k) :=
  OrderedD.nineteen p (places p) (depthIndex p) (retainedOrder (depthIndex p))
    large (arity p large logs) logs z

theorem printed_joint : ∃D : Decider,∃o : Fin D.k,∃A e n₀ : ℕ,
    ∀p : OrderedExtents.Input,n₀≤p.N→∀(k : ℕ)(fixed : Fin k→Bool),
    2*lengthSum (host p.F fixed)=PermissionUniversalSchedule.mass p.level→
    let n:=names p k
    ∃(sites : 0<(ids p.F fixed).n)(groups : 0<mainGroups n),
    let q:=request p fixed sites groups
    ∃t≤A*(q.raw.length+1)^e,
      FileCall.Returns D o (Fields.word q.raw) (Fields.word q.directory) t (A*(q.raw.length+1)^e) ∧
      ∃z : Choice (TwoPrinted.fit p.N) (owner p fixed sites groups) (appendixOwner p)
        (margins p.N 3840),
        CountPrices (OrderedCount.answer p fixed) z ∧
        Fintype.card (Coordinates (mainCoordinates n-1) (depthIndex p))≤40*Nat.clog 2 p.N ∧
        (∀c : Coordinates (mainCoordinates n-1) (depthIndex p),
          p.N≤30720000*margins p.N 3840 c*(3840*RouteBias.width c).sqrt) ∧
        ∀b : Fin (p.N/6)→Bool→Bool,
          OrderedCount.answer p fixed
            (WordRestriction.assignment (SixPorts.source (TwoPrinted.fit p.N) z.labels z.copies) b)=
            ∏i,((b i false).toNat+(b i true).toNat) := by
  obtain ⟨D,o,A,e,m₀,printed⟩ := OrderedMain.printed
  obtain ⟨a₀,largeLogs⟩ := eventually_atTop.mp
    (MainSparse.clog_atTop.eventually (eventually_ge_atTop 101000000))
  obtain ⟨s₀,source⟩ := eventually_atTop.mp owned_source
  refine ⟨D,o,A,e,max 2 (max m₀ (max a₀ s₀)),?_⟩
  intro p large k fixed schedule n
  have two : 2≤p.N := by omega
  have logs : 101000000≤Nat.clog 2 p.N := largeLogs _ (by omega)
  obtain ⟨sites,groups,times,alphabet,words_,t,clock,returned,loads⟩ :=
    printed p (by omega) k fixed
  letI : Nonempty (Fin (mainGroups n)) := Fin.pos_iff_nonempty.mp groups
  have left_ : ∀z,Fintype.card (Fin (mainGroups n))^(mainCoordinates n-1+1)*
      size (owner p fixed sites groups) z≤3840*P (N:=p.N) (K:=p.k) := by
    intro z
    have h := loads z
    rw [schedule] at h
    have bound := h.trans (p.padded_mass two (by omega))
    simpa only [Fintype.card_fin] using bound
  obtain ⟨z,prices,coords,scale,minor⟩ := source p.N (by omega)
    (mainCoordinates n-1) (depthIndex p) (Fin (mainGroups n)) (0:Fin p.N)
    (owner p fixed sites groups) (appendixOwner p) (OrderedCount.answer p fixed)
    (OrderedCount.count p fixed) left_ (appendix_density p two logs)
    (by simpa only [Fintype.card_fin] using alphabet)
  exact ⟨sites,groups,t,clock,returned,z,prices,coords,scale,minor⟩

end Paper7.OrdinaryMenuPublic.OrderedJoint
#print axioms Paper7.OrdinaryMenuPublic.OrderedJoint.arity
#print axioms Paper7.OrdinaryMenuPublic.OrderedJoint.appendix_density
#print axioms Paper7.OrdinaryMenuPublic.OrderedJoint.printed_joint
