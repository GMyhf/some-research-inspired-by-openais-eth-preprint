import Paper7.OrdinaryMenuOrderedJoint
import Paper7.OrdinaryMenuSingleCuts

/-! Separate common-split restrictions for the two actual printed routes.
The polynomial word bounds are proved on the chronological permission
CNF, with its own names and literal incidence count. -/
set_option maxHeartbeats 1400000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedSeparate
open DefinitionalCNF CNFCloning OrdinaryPermissions PhysicalCells CopyCuts
open OrdinaryMenuCore OrdinaryMenuCore.Padded OrderedExtents OrderedJoint OrderedMain
open SourceUnions HeavyWords TwoPrinted Filter
open NativeDfsControl NativeDfsControl.Files CircuitLanguages
open CircuitLanguages.Preparation ReductionLanguages
open scoped Classical Topology BigOperators
attribute [local irreducible] OrderedExtents.Input.F

/-- The same single-route restriction with its finite cardinal evaluated
before it enters the large printed-scope dependent type. -/
theorem single_fin {N K u r:ℕ} [NeZero r] [Nonempty (Fin K)]
    (root:Fin N) (owner:CopyCuts.Port N K→Word u (Fin r)) (C:ℕ)
    (load:∀z,r^(u+1)*size owner z≤C*Fintype.card (CopyCuts.Port N K))
    (orbit:4*C<3*r) (capacity:128*r^(u+1)≤N):
    ∃z:WordRestriction.Source N (N/(128*r^(u+1))) K u (Fin r),
      (∀i,owner (WordRestriction.pin z i)=z.words i.2) ∧
      ∀b,CopyCuts.countCNF root (WordRestriction.assignment z b)=
        ∏i,((b i false).toNat+(b i true).toNat) :=by
  have result:=single root owner C
    (by simpa only [Fintype.card_fin] using load)
    (by simpa only [Fintype.card_fin] using orbit)
    (by simpa only [Fintype.card_fin] using capacity)
  rw [Fintype.card_fin] at result
  exact result

theorem live_pairs (N S : ℕ) (positive : 0<S) (room : 128*S≤N) :
    N≤256*S*(N/(128*S)) := by
  have denominator : 0<128*S := Nat.mul_pos (by decide) positive
  have one : 1≤N/(128*S) := (Nat.le_div_iff_mul_le denominator).mpr (by omega)
  have remain := Nat.mod_lt N denominator
  have split := Nat.mod_add_div N (128*S)
  nlinarith

theorem main_word_bound (p : OrderedExtents.Input) {k r Q : ℕ} (fixed : Fin k → Bool)
    (large : 2≤p.N) (logs : 200000≤Nat.clog 2 p.N) (positive : 0<r)
    (schedule : 2*lengthSum (host p.F fixed)=PermissionUniversalSchedule.mass p.level)
    (printed : (r^Q)^256≤2*names p k) :
    (r^Q)^16≤15360*p.N^4 := by
  have used : names p k≤lengthSum (host p.F fixed) := by
    rw [literal_count]
    exact Nat.add_le_add_right p.used _
  have total := p.padded_mass large logs
  have population := PrintedWidths.population_upper large
  have bound : 2*names p k≤15360*p.N^4 := by
    nlinarith only [used,schedule,total,population]
  exact (Nat.pow_le_pow_right (Nat.pow_pos positive) (by decide : 16≤256)).trans
    (printed.trans bound)

theorem appendix_word_bound (p : OrderedExtents.Input) (large : 2≤p.N)
    (logs : 101000000≤Nat.clog 2 p.N) :
    (64^(depthIndex p+1))^16≤38912*p.N^4 := by
  have record := p.record_bound large
  have used := p.used
  have towns := p.large_names large
  have upper := (PermissionUniversalSchedule.sizes p.records p.sites).2.2
  change 2^p.level<128*(p.records+2*p.sites+2) at upper
  have raw : 2^p.level≤512*(2*p.sites) := by omega
  have scheduled := OrderedJoint.arity p large logs
  have exp : 96*(depthIndex p+1)≤p.level := by
    change 2*(p.level/131072)=2*(depthIndex p+1) at scheduled
    omega
  have eq : (64^(depthIndex p+1))^16=(2:ℕ)^(96*(depthIndex p+1)) := by
    rw [show 64=(2:ℕ)^6 from rfl,←pow_mul,←pow_mul]
    congr 1
    omega
  have core := p.leading 1 large (by omega)
  rw [p.wires] at core
  have population := PrintedWidths.population_upper large
  rw [eq]
  exact (Nat.pow_le_pow_right (by decide) exp).trans
    (raw.trans (by nlinarith only [core,population]))

theorem printed_separate : ∃D : Decider,∃o : Fin D.k,∃A e n₀ : ℕ,
    ∀p : OrderedExtents.Input,n₀≤p.N→∀(k : ℕ)(fixed : Fin k→Bool),
    2*lengthSum (host p.F fixed)=PermissionUniversalSchedule.mass p.level→
    let n:=names p k
    ∃(sites : 0<(ids p.F fixed).n)(groups : 0<mainGroups n),
    let q:=request p fixed sites groups
    ∃t≤A*(q.raw.length+1)^e,
      FileCall.Returns D o (Fields.word q.raw) (Fields.word q.directory) t (A*(q.raw.length+1)^e) ∧
      ∃zm : WordRestriction.Source p.N (p.N/(128*q.r^q.Q)) p.k
          (mainCoordinates n-1) (Fin q.r),
      ∃zd : WordRestriction.Source p.N (p.N/(128*64^(depthIndex p+1))) p.k
          (depthIndex p) (Fin 64),
        p.N.sqrt/128≤p.N/(128*q.r^q.Q) ∧
        p.N.sqrt/128≤p.N/(128*64^(depthIndex p+1)) ∧
        (∀i,owner p fixed sites groups (WordRestriction.pin zm i)=zm.words i.2) ∧
        (∀i,appendixOwner p (WordRestriction.pin zd i)=zd.words i.2) ∧
        (∀b,OrderedCount.answer p fixed (WordRestriction.assignment zm b)=
          ∏i,((b i false).toNat+(b i true).toNat)) ∧
        (∀b,OrderedCount.answer p fixed (WordRestriction.assignment zd b)=
          ∏i,((b i false).toNat+(b i true).toNat)) := by
  obtain ⟨D,o,A,e,m₀,printed⟩ := OrderedMain.printed
  obtain ⟨l₀,largeLogs⟩ := eventually_atTop.mp
    (MainSparse.clog_atTop.eventually (eventually_ge_atTop 101000000))
  obtain ⟨a₀,alphabet⟩ := eventually_atTop.mp
    (MainSparse.clog_atTop.eventually (OrdinaryMenuCore.main_alphabet 5121))
  obtain ⟨s₀,mainRoom⟩ := eventually_atTop.mp (growing_room 15360)
  obtain ⟨d₀,appendixRoom⟩ := eventually_atTop.mp (growing_room 38912)
  refine ⟨D,o,A,e,max 2 (max m₀ (max l₀ (max a₀ (max s₀ d₀)))),?_⟩
  intro p large k fixed schedule n
  have two : 2≤p.N := by omega
  have logs : 101000000≤Nat.clog 2 p.N := largeLogs _ (by omega)
  have nlarge : p.N≤n := (p.large_names two).trans (Nat.le_add_right ..)
  have alph : 5121≤mainGroups n := alphabet n (by omega)
  obtain ⟨sites,groups,times,_,words,t,clock,returned,loads⟩ := printed p (by omega) k fixed
  let q:=request p fixed sites groups
  letI : NeZero (mainGroups (names p k)) := ⟨Nat.ne_of_gt groups⟩
  letI : NeZero q.r := ⟨Nat.ne_of_gt groups⟩
  letI : Nonempty (Fin q.r) := Fin.pos_iff_nonempty.mp groups
  letI : Nonempty (Fin p.k) := Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies p.N)
  have mainCap := mainRoom p.N (by omega) (q.r^q.Q) (Nat.pow_pos groups)
    (main_word_bound p fixed two (by omega) groups schedule words)
  have dCap := appendixRoom p.N (by omega) (64^(depthIndex p+1)) (by positivity)
    (appendix_word_bound p two logs)
  have mainLoad : ∀z,Fintype.card (Fin q.r)^(mainCoordinates n-1+1)*
      size (owner p fixed sites groups) z≤3840*P (N:=p.N) (K:=p.k) := by
    intro z
    have h := loads z
    rw [schedule] at h
    simpa only [Fintype.card_fin] using h.trans (p.padded_mass two (by omega))
  have dLoad : ∀z,Fintype.card (Fin 64)^(depthIndex p+1)*
      size (appendixOwner p) z≤19*P (N:=p.N) (K:=p.k) := by
    simpa only [Fintype.card_fin] using appendix_density p two logs
  obtain ⟨zm,mainOwner,countM⟩ := single_fin (0:Fin p.N) (owner p fixed sites groups) 3840
    (by simpa only [Fintype.card_fin] using mainLoad)
    (by change 5121≤mainGroups (names p k) at alph;omega)
    mainCap.1
  obtain ⟨zd,dOwner,countD⟩ := single_fin (0:Fin p.N) (appendixOwner p) 19
    (by simpa only [Fintype.card_fin] using dLoad) (by decide) dCap.1
  refine ⟨sites,groups,t,clock,returned,zm,zd,mainCap.2,dCap.2,mainOwner,dOwner,?_,?_⟩
  · intro b
    rw [OrderedCount.count]
    exact countM b
  · intro b
    rw [OrderedCount.count]
    exact countD b

end Paper7.OrdinaryMenuPublic.OrderedSeparate
#print axioms Paper7.OrdinaryMenuPublic.OrderedSeparate.single_fin
#print axioms Paper7.OrdinaryMenuPublic.OrderedSeparate.live_pairs
#print axioms Paper7.OrdinaryMenuPublic.OrderedSeparate.main_word_bound
#print axioms Paper7.OrdinaryMenuPublic.OrderedSeparate.appendix_word_bound
#print axioms Paper7.OrdinaryMenuPublic.OrderedSeparate.printed_separate
