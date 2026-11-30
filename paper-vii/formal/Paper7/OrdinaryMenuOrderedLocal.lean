import Paper7.OrdinaryMenuOrderedCount
import Paper7.AlgebraNativePublicCNFLocal

/-! Positive permissions on the actual chronological source. Every sign
in the completed ordinary file depends only on permissions whose literal
unit has that physical row. This includes all unchanged and fresh rows. -/
set_option maxHeartbeats 1400000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedLocal
open DefinitionalCNF OrdinaryPermissions CNFCloning CopyCuts SourceFormula
open OrdinaryMenuCore.Padded OrderedSurface OrderedCount
open NativeNetwork NativeShadow NativeShadow.Frozen NativePublicFamily
open scoped Classical BigOperators

theorem rename_bit {X Y : Type} (f : X → Y) (F : CNF X) (i j : ℕ) :
    bitAt (rename f F) i j = bitAt F i j := by
  simp only [bitAt,rename,List.getElem?_map]
  cases F[i]? with
  | none => simp
  | some C =>
      simp only [Option.map_some,Option.getD_some,List.getElem?_map]
      cases C[j]? <;> simp

theorem numeric_bit {m n : ℕ} (F : CNF (Fin m)) (G : CNF (Fin n))
    (i j : ℕ)
    (same : (rename Fin.val F)[i]? = (rename Fin.val G)[i]?) :
    bitAt F i j = bitAt G i j := by
  rw [←rename_bit Fin.val F,←rename_bit Fin.val G]
  exact congrArg (fun row : Option (List (ℕ × Bool)) =>
    ((((row.getD [])[j]?).map Prod.snd).getD false)) same

theorem host_bit {X : Type} (F : CNF X) {k : ℕ} (fixed : Fin k → Bool)
    (i j : ℕ) :
    bitAt (host F fixed) i j =
      if i < F.length then bitAt F i j else bitAt (unitRows fixed) (i-F.length) j := by
  by_cases h : i < F.length
  · have h' : i < (rename (Sum.inl (β:=Fin k)) F).length := by
      simpa only [rename,List.length_map] using h
    rw [if_pos h]
    change bitAt (rename (Sum.inl (β:=Fin k)) F ++
      rename (Sum.inr (α:=X)) (unitRows fixed)) i j = _
    simp only [bitAt,List.getElem?_append_left h']
    exact rename_bit (Sum.inl (β:=Fin k)) F i j
  · have h' : (rename (Sum.inl (β:=Fin k)) F).length ≤ i := by
      simpa only [rename,List.length_map] using (Nat.le_of_not_gt h)
    rw [if_neg h]
    change bitAt (rename (Sum.inl (β:=Fin k)) F ++
      rename (Sum.inr (α:=X)) (unitRows fixed)) i j = _
    simp only [bitAt,List.getElem?_append_right h']
    simpa only [rename,List.length_map] using
      rename_bit (Sum.inr (α:=X)) (unitRows fixed) (i-F.length) j

theorem host_local {X : Type} (F G : CNF X) {k : ℕ} (fixed : Fin k → Bool)
    (len : F.length=G.length) (i j : ℕ)
    (old : i < F.length → bitAt F i j=bitAt G i j) :
    bitAt (host F fixed) i j=bitAt (host G fixed) i j := by
  rw [host_bit,host_bit,←len]
  split
  · exact old ‹_›
  · rfl

variable (p : OrderedExtents.Input) {k : ℕ} (fixed : Fin k → Bool)

theorem core_length (x : Port p.N p.k → Bool) : (core p x).length=p.F.length := by
  have h := congrArg List.length
    (OrderedSurface.Input.same p (OrderedPopulation.positiveSigns p.d p.k x))
  simpa only [OrdinaryPermissions.incidences,List.length_map] using h.symm

theorem core_local (x y : Port p.N p.k → Bool) (i j : ℕ)
    (same : ∀ e, (p.pins e).1.val=i → x e=y e) :
    bitAt (core p x) i j=bitAt (core p y) i j := by
  change bitAt (castForm _ _) i j=bitAt (castForm _ _) i j
  rw [cast_bit,cast_bit]
  apply numeric_bit
  apply OrderedSignFile.positive_row
  intro e h
  apply same e
  exact (OrderedSourcePins.actual p.d (GlobalParitySignedModels.w p.d) p.k p.spin e).1.1.trans h

def oldSigns (x : Port p.N p.k → Bool) : FixedClause.Signs p.F :=
  OrdinaryMenuPermission.readSign p.F (core p x)

theorem old_signs_local {A : Type} (l : Fin p.F.length → A)
    (x y : Port p.N p.k → Bool) (g : A)
    (same : ∀ e, l (p.pins e).1=g → x e=y e)
    (q : Position p.F) (owned : l q.1=g) :
    oldSigns p x q=oldSigns p y q := by
  apply core_local
  intro e h
  apply same e
  have eq : (p.pins e).1=q.1 := Fin.ext h
  rw [eq]
  exact owned

def signs (x : Port p.N p.k → Bool) : FixedClause.Signs (host p.F fixed) :=
  OrdinaryMenuPermission.readSign (host p.F fixed) (formula p fixed x)

def owner {A : Type} (l : Fin (host p.F fixed).length → A) (e : Port p.N p.k) : A :=
  l (clause p.F fixed (p.pins e).1)

theorem signs_local {A : Type} (l : Fin (host p.F fixed).length → A)
    (x y : Port p.N p.k → Bool) (g : A)
    (same : ∀ e, owner p fixed l e=g → x e=y e)
    (q : Position (host p.F fixed)) (owned : l q.1=g) :
    signs p fixed x q=signs p fixed y q := by
  change bitAt (host (core p x) fixed) q.1.val q.2.val =
    bitAt (host (core p y) fixed) q.1.val q.2.val
  apply host_local _ _ _ ((core_length p x).trans (core_length p y).symm)
  intro _
  apply core_local
  intro e h
  apply same e
  have eq : clause p.F fixed (p.pins e).1=q.1 := Fin.ext h
  unfold owner
  rw [eq]
  exact owned

variable {S B R : Type} [CommRing S] [CommRing B] [CommRing R] [Algebra ℚ R]
  [Algebra TruncatedProbeMenu.Base B] {I : Type} [Fintype I]
  (D : NativeShadow.Order S B R)
  (G : Frozen S (NativeSigns.net (A:=B) (host p.F fixed)))
  (b : Module.Basis I TruncatedProbeMenu.Base B)

def childOwner (t : G.Point) (e : Port p.N p.k) : Fin 64 :=
  owner p fixed (fun c => (G.views t).rg (.inr c)) e

theorem factor_local (x y : Port p.N p.k → Bool) (s : ℕ) (t : G.Point)
    (j : G.Probe) (β : G.Choice s t) (g : Fin 64)
    (same : ∀ e, childOwner p fixed G t e=g → x e=y e) :
    NativePublicCNF.factor D (host p.F fixed) G b s t j β g (signs p fixed x) =
      NativePublicCNF.factor D (host p.F fixed) G b s t j β g (signs p fixed y) := by
  apply NativePublicCNFLocal.factor_local
  exact signs_local p fixed (fun c => (G.views t).rg (.inr c)) x y g same

end Paper7.OrdinaryMenuPublic.OrderedLocal
#print axioms Paper7.OrdinaryMenuPublic.OrderedLocal.rename_bit
#print axioms Paper7.OrdinaryMenuPublic.OrderedLocal.core_local
#print axioms Paper7.OrdinaryMenuPublic.OrderedLocal.old_signs_local
#print axioms Paper7.OrdinaryMenuPublic.OrderedLocal.signs_local
#print axioms Paper7.OrdinaryMenuPublic.OrderedLocal.factor_local
