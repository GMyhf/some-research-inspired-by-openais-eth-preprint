import Paper7.OrdinaryMenuPaddedOriginal
import Paper7.OrdinaryMenuPaddedBudget

/-! Owner restrictions on any genuinely printed permission formula.
The numerical clause order is arbitrary. Only the actual injection,
actual owner loads and the original count correspondence are used. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded
open DefinitionalCNF CNFCloning PhysicalCells TwoPrinted SourceUnions HeavyWords
open RouteBias TwoLayouts ReceiverPhysical ReceiverHosts CopyCuts Filter
open scoped Classical BigOperators Topology
local instance (N:ℕ):Nonempty (Fin (printedK N)):=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies N)

variable {N k u v:ℕ} {A:Type} [Fintype A] [DecidableEq A] [Nonempty A]
  {x:Ports N→Word u A} {y:Ports N→Word v (Fin 64)}
  {m:Coordinates u v→ℕ} {fit:6*k≤N}

def CountPrices (value:(Ports N→Bool)→ℕ) (z:Choice fit x y m):Prop:=
  ∀{J R L F:Type} [Fintype J] [CommRing R] [Field L] [Field F]
    (family:J→ReceiverPhysical.Record (cut x y z.left z.right) L)
    (φ:R→+*L) (ψ:R→+*F) (_:Function.Injective φ)
    (out:(Ports N→Bool)→R) (_:∀a,φ (out a)=∑j,readout (family j) a),
    (((2:F)=0)→(∀a,ψ (out a)=(value a:F))→
      1≤∑j,(Fintype.card (Keys (family j)):ℚ)/2^m (family j).cut) ∧
    ((∀a,value a≤1→ψ (out a)=(value a:F))→
      1/(k+1:ℚ)≤∑j,(Fintype.card (Keys (family j)):ℚ)/2^m (family j).cut)

omit [Fintype A] [Nonempty A] in
theorem count_prices (root:Fin N) (value:(Ports N→Bool)→ℕ)
    (same:∀a,value a=countCNF root a) (z:Choice fit x y m):
    CountPrices value z ↔ ReceiverHosts.Prices z root:=by
  simp only [CountPrices,ReceiverHosts.Prices,same]

theorem owned_source:∀ᶠ N:ℕ in atTop,∀(u v:ℕ)(A:Type)
    [Fintype A][DecidableEq A][Nonempty A](root:Fin N)
    (x:Ports N→Word u A)(y:Ports N→Word v (Fin 64))
    (value:(Ports N→Bool)→ℕ),
    (∀a,value a=countCNF root a)→
    (∀w,Fintype.card A^(u+1)*size x w≤3840*P (N:=N) (K:=printedK N))→
    (∀w,64^(v+1)*size y w≤19*P (N:=N) (K:=printedK N))→
    5120≤Fintype.card A→
    ∃z:Choice (TwoPrinted.fit N) x y (margins N 3840),
      CountPrices value z ∧
      Fintype.card (Coordinates u v)≤40*Nat.clog 2 N ∧
      (∀q:Coordinates u v,N≤30720000*margins N 3840 q*(3840*RouteBias.width q).sqrt) ∧
      ∀b:Fin (N/6)→Bool→Bool,
        value (WordRestriction.assignment (SixPorts.source (TwoPrinted.fit N) z.labels z.copies) b)=
          ∏i,((b i false).toNat+(b i true).toNat):=by
  filter_upwards [eventual_funds 3840 40,eventually_ge_atTop 12]
    with N funds large
  intro u v A _ _ _ root x y value same main_ app alphabet
  letI:Nonempty (Ports N):=Fintype.card_pos_iff.mp (old_positive (N:=N) (by omega))
  have left_:=logarithmic (N:=N) (C:=3840) (by omega)
    (width_of_owner (by omega:2≤Fintype.card A) x main_)
  have right_:∀w,Fintype.card (Fin 64)^(v+1)*size y w≤19*P (N:=N) (K:=printedK N):=by
    simpa only [Fintype.card_fin] using app
  have rightBound:=logarithmic (N:=N) (C:=19) (by omega)
    (width_of_owner (by decide:2≤Fintype.card (Fin 64)) y right_)
  have coordinates:Fintype.card (Coordinates u v)≤40*Nat.clog 2 N:=by
    simp only [Coordinates,Fintype.card_sum,Fintype.card_fin]
    have c:Nat.clog 2 (4*3840+1)≤16:=
      (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr (by decide)
    have e:Nat.clog 2 (4*19+1)≤7:=
      (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr (by decide)
    have pos:0<Nat.clog 2 N:=Nat.clog_pos (by decide) (by omega)
    omega
  obtain ⟨z,prices,scale⟩:=cuts_price (CM:=3840) (CD:=19) root x y main_ right_
    (by omega) (by decide) (by decide) large (funds _ coordinates)
  refine ⟨z,(count_prices root value same z).mpr prices,coordinates,scale,?_⟩
  intro b
  rw [same]
  exact SixSwitch.ordinary (SixPorts.rep (TwoPrinted.fit N) z.labels z.copies)
    root (by omega) (TwoPrinted.fit N) z.labels b

def wireInjection {X:Type} {Z:Type} (F:CNF X) (pin:Z↪Position F):Z↪Position F×Bool:=
  pin.trans ⟨fun p=>(p,true),fun _ _ h=>congrArg Prod.fst h⟩

def injectedOwner {X Z:Type} {v:ℕ} (F:CNF X) (pin:Z↪Position F)
    (cell:Position F×Bool→DWord v×DWord v) (order:DOrder v):Z→Word v (Fin 64):=
  fun p=>(ownerProjection order (cell (wireInjection F pin p))).1

theorem injected_d_full {X:Type} {N v:ℕ} (F:CNF X) (pin:Ports N↪Position F)
    (cell:Position F×Bool→DWord v×DWord v) (order:DOrder v)
    (t:ℕ) (ht:0<t) (Δ:ℕ)
    (raw:t*Fintype.card (Position F×Bool)≤(18*t+1)*P (N:=N) (K:=printedK N))
    (ample:2*t^2*(cellCount v)^2*Δ≤Fintype.card (Position F×Bool))
    (collision:∀z,((size cell z:ℚ)-(Fintype.card (Position F×Bool):ℚ)/cellCount v)^2≤
      2*Fintype.card (Position F×Bool)*Δ) (w:Word v (Fin 64)):
    t^2*(64^(v+1)*size (injectedOwner F pin cell order) w)≤
      (t+1)*(18*t+1)*P (N:=N) (K:=printedK N):=by
  let M:=Fintype.card (Position F×Bool)
  have cells(z:DWord v×DWord v):t*(cellCount v*size cell z)≤(t+1)*M:=
    cell_eps (d:=Fintype.card_pos) ht ample (collision z)
  have one:=projection (wireInjection F pin) cell (ownerProjection order) t ht _ cells w
  change t*(Fintype.card (Word v (Fin 64))*size (injectedOwner F pin cell order) w)≤(t+1)*M at one
  have size_:Fintype.card (Word v (Fin 64))=64^(v+1):=by
    simp only [Word,Fintype.card_fun,Fintype.card_fin]
  rw [size_] at one
  calc _=t*(t*(64^(v+1)*size (injectedOwner F pin cell order) w)):=by ring
       _≤t*((t+1)*M):=Nat.mul_le_mul_left t one
       _=(t+1)*(t*M):=by ring
       _≤(t+1)*((18*t+1)*P):=Nat.mul_le_mul_left _ raw
       _=_:=by ring

theorem injected_d_nineteen {X:Type} {N v:ℕ} (F:CNF X) (pin:Ports N↪Position F)
    (cell:Position F×Bool→DWord v×DWord v) (order:DOrder v) (Δ:ℕ)
    (raw:100*Fintype.card (Position F×Bool)≤1801*P (N:=N) (K:=printedK N))
    (ample:20000*(cellCount v)^2*Δ≤Fintype.card (Position F×Bool))
    (collision:∀z,((size cell z:ℚ)-(Fintype.card (Position F×Bool):ℚ)/cellCount v)^2≤
      2*Fintype.card (Position F×Bool)*Δ) (w:Word v (Fin 64)):
    64^(v+1)*size (injectedOwner F pin cell order) w≤19*P (N:=N) (K:=printedK N):=by
  have result:=injected_d_full F pin cell order 100 (by decide) Δ raw ample collision w
  omega

end Paper7.OrdinaryMenuCore.Padded
#print axioms Paper7.OrdinaryMenuCore.Padded.owned_source
#print axioms Paper7.OrdinaryMenuCore.Padded.injected_d_full
#print axioms Paper7.OrdinaryMenuCore.Padded.injected_d_nineteen
