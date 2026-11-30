import Paper7.OrdinaryMenuOrderedLocal
import Paper7.OrdinaryMenuPublicChart
import Paper7.OrdinaryMenuPaddedOwnedReadout

/-! Numerical native children of the actual signed ordinary completion.
Their canonical lifts only read positive permissions in their own old
clause group. Fixed filler and marker tables introduce no private signs. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedNativeLocal
open DefinitionalCNF CNFCloning OrdinaryPermissions CopyCuts SourceFormula SourceHost
open NativeNetwork NativeShadow NativeShadow.Frozen NativePublicFamily
open OrderedCount OrderedLocal MvPolynomial Finset
open scoped Classical BigOperators
attribute [local irreducible] OrderedExtents.Input.F

variable (p : OrderedExtents.Input) {a h : ℕ}
variable {S B R : Type} [CommRing S] [CommRing B] [CommRing R] [Algebra ℚ R]

def input (x : Port p.N p.k → Bool) : MvPolynomial (Position p.F) B →+* B :=
  NativePublicCNF.input p.F (oldSigns p x)

abbrev graph (l : Nodes p.F → SourceSeats.Word a 64)
    (c : Position p.F → SourceSeats.Word a 64) : Net (MvPolynomial (Position p.F) B) :=
  OrdinaryMenu.graph (h:=h) (sideOwner p.F) l c (NativeSigns.tables p.F)

variable (l : Nodes p.F → SourceSeats.Word a 64)
  (c : Position p.F → SourceSeats.Word a 64)

theorem root_count (x : Port p.N p.k → Bool) :
    contraction (NativeNetwork.revalue (input (B:=B) p x) (graph (h:=h) p l c)) =
      (Nat.card (OrdinaryMenuThreshold.Model (core p x)) : B) := by
  rw [NativeNetwork.revalue_contraction]
  have original := OrdinaryMenu.original_count (h:=h) (sideOwner p.F) l c
    (NativeSigns.tables (A:=B) p.F)
  change contraction (graph (h:=h) (B:=B) p l c)=contraction (NativeSigns.net p.F) at original
  rw [original]
  have value := NativeSigns.actual_count (A:=B) p.F (oldSigns p x)
  have identity : FixedClause.repaint p.F (oldSigns p x)=core p x :=
    OrdinaryMenuPermission.original_file p.F (core p x)
      (OrderedSurface.Input.same p (OrderedPopulation.positiveSigns p.d p.k x))
  rw [identity] at value
  simpa only [Nat.card_eq_fintype_card] using value

theorem padded_count {k : ℕ} (fixed : Fin k → Bool) (x : Port p.N p.k → Bool) :
    contraction (NativeNetwork.revalue (input (B:=B) p x) (graph (h:=h) p l c)) =
      (OrderedCount.answer p fixed x : B) := by
  rw [root_count,OrderedCount.answer,OrderedCount.formula,OrdinaryMenuCore.Padded.value]

theorem old_table_local (r : Nodes p.F → Fin 64) (x y : Port p.N p.k → Bool)
    (g : Fin 64) (same : ∀ e, r (.inr (p.pins e).1)=g → x e=y e)
    (v : Nodes p.F) (owned : r v=g)
    (z : {e : Position p.F × Bool // sideOwner p.F e=v} → Bool) :
    input (B:=B) p x (NativeSigns.tables p.F v z)=
      input p y (NativeSigns.tables p.F v z) := by
  rcases v with v|f
  · simp only [input,NativePublicCNF.input,NativeSigns.tables,WireCopies.table,map_sum]
    apply sum_congr rfl
    intro bit _
    split <;> simp
  · exact NativePublicCNFLocal.clause_local (B:=B) p.F (oldSigns p x) (oldSigns p y) f
      (fun j => old_signs_local p (fun f => r (.inr f)) x y g same ⟨f,j⟩ owned)
      (fun q => z ⟨(q.val,true),congrArg Sum.inr q.property⟩)

variable (G : Frozen S (graph (h:=h) (B:=B) p l c))

def owner (t : G.Point) (e : Port p.N p.k) : Fin 64 :=
  (G.views t).rg (.inl (.inl (.inr (p.pins e).1)))

theorem row_local (x y : Port p.N p.k → Bool) (t : G.Point) (g : Fin 64)
    (same : ∀ e, owner p l c G t e=g → x e=y e)
    (v : (graph (h:=h) (B:=B) p l c).V) (owned : (G.views t).rg v=g)
    (z : (graph (h:=h) (B:=B) p l c).E → Bool) :
    input p x ((graph (h:=h) (B:=B) p l c).lval v z)=
      input p y ((graph (h:=h) (B:=B) p l c).lval v z) := by
  rcases v with (v|v)|v
  · exact old_table_local p (fun v => (G.views t).rg (.inl (.inl v))) x y g same v owned
      (fun e => z (.inl (.inl e.val)))
  · simp only [MarkerHost.host,
      SourceHost.combined,SourceHost.disjoint,Sum.elim_inl,Sum.elim_inr,SourceHost.forced]
    split_ifs <;> simp
  · simp only [MarkerHost.host,SourceHost.disjoint,
      Sum.elim_inr,MarkerHost.markedNet,MarkerHost.signed]
    split_ifs <;> simp

theorem column_local (x y : Port p.N p.k → Bool)
    (v : (graph (h:=h) (B:=B) p l c).W)
    (z : (graph (h:=h) (B:=B) p l c).E → Bool) :
    input p x ((graph (h:=h) (B:=B) p l c).rval v z)=
      input p y ((graph (h:=h) (B:=B) p l c).rval v z) := by
  rcases v with (v|v)|v
  · change input p x (if z (.inl (.inl (v,false)))=z (.inl (.inl (v,true))) then 1 else 0)=
      input p y (if z (.inl (.inl (v,false)))=z (.inl (.inl (v,true))) then 1 else 0)
    split <;> simp
  · change input p x (if z (.inl (.inr (v,false)))=z (.inl (.inr (v,true))) then 1 else 0)=
      input p y (if z (.inl (.inr (v,false)))=z (.inl (.inr (v,true))) then 1 else 0)
    split <;> simp
  · change input p x (if z (.inr (v,false))=z (.inr (v,true)) then 1 else 0)=
      input p y (if z (.inr (v,false))=z (.inr (v,true)) then 1 else 0)
    split <;> simp

variable [Algebra TruncatedProbeMenu.Base B] {I : Type} [Fintype I]
  (D : NativeShadow.Order S B R) (basis : Module.Basis I TruncatedProbeMenu.Base B)

def factor (q : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice q t)
    (g : Fin 64) (x : Port p.N p.k → Bool) : B :=
  NativePublicFamily.factor D G basis (fun x => input p x) q t j β g x

theorem factor_local (x y : Port p.N p.k → Bool) (q : ℕ) (t : G.Point)
    (j : G.Probe) (β : G.Choice q t) (g : Fin 64)
    (same : ∀ e, owner p l c G t e=g → x e=y e) :
    factor p l c G D basis q t j β g x=factor p l c G D basis q t j β g y :=
  NativePublicLocal.lift_eq D G basis (input p x) (input p y) q t j β g
    (row_local p l c G x y t g same) (fun v _ => column_local p l c x y v)

def fill (t : G.Point) (g : Fin 64)
    (x : {e : Port p.N p.k // owner p l c G t e=g} → Bool) : Port p.N p.k → Bool :=
  fun e => if h : owner p l c G t e=g then x ⟨e,h⟩ else false

def localFactor (q : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice q t)
    (g : Fin 64) (x : {e : Port p.N p.k // owner p l c G t e=g} → Bool) : R :=
  D.embed (factor p l c G D basis q t j β g (fill p l c G t g x))

theorem reads_group (q : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice q t)
    (g : Fin 64) (x : Port p.N p.k → Bool) :
    localFactor p l c G D basis q t j β g (fun e => x e.val)=
      D.embed (factor p l c G D basis q t j β g x) := by
  apply congrArg D.embed
  apply factor_local
  intro e he
  simp only [fill,dif_pos he]

def terminal (q : ℕ) (x : Port p.N p.k → Bool) : B :=
  NativePublicFamily.terminal D G basis (fun x => input p x) q x

theorem expanded (q : ℕ) (x : Port p.N p.k → Bool) :
    D.embed (terminal p l c G D basis q x)=
      ∑t : G.Point,∑j : G.Probe,∑β : G.Choice q t,
        NativePublicFamily.weight D G t j *
          ∏g : Fin 64,localFactor p l c G D basis q t j β g (fun e => x e.val) := by
  simp only [reads_group]
  exact (NativePublicFamily.original D G basis (fun x => input p x) q).1 x

theorem terminal_residue {F : Type} [CommRing F] (ψ : B →+* F) (two : (2:F)=0)
    {k : ℕ} (fixed : Fin k → Bool) (q : ℕ) (x : Port p.N p.k → Bool) :
    ψ (terminal p l c G D basis q x)=(OrderedCount.answer p fixed x : F) := by
  have result := (NativePublicFamily.original D G basis (fun x => input p x) q).2.2 F ψ two x
  rw [padded_count p l c fixed x,map_natCast] at result
  exact result

end Paper7.OrdinaryMenuPublic.OrderedNativeLocal
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeLocal.root_count
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeLocal.row_local
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeLocal.factor_local
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeLocal.expanded
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeLocal.terminal_residue
