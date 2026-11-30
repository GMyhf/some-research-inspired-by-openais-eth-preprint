import Paper7.OrdinaryMenuPaddedDLayouts
import Paper7.OrdinaryMenuPaddedPhysicalSchedule

/-! The separate D cut on the very same physical completion. Transport
between the retained word's length and the packing's length preserves
the actual graph chooser, not just a collision bound. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded
open DefinitionalCNF CNFCloning OrdinaryPermissions PhysicalCells TwoPrinted
open OrdinaryMenuPublic SourceFormula SourceUnions HeavyWords Filter
open scoped Classical Topology BigOperators
attribute [local irreducible] HCPermissions.immutable

theorem old_label_transport {X:Type} (F:CNF X) (names:Order X)
    (positions:Order (Position F)) {a b:ℕ} (eq_:a=b) (v:Nodes F) (i:Fin b):
    NamedD.oldLabel F names positions b v i=
      NamedD.oldLabel F names positions a v (Fin.cast eq_.symm i):=by
  subst b
  rfl

theorem subdivision_label_transport {X:Type} (F:CNF X) (names:Order X)
    (positions:Order (Position F)) {a b:ℕ} (eq_:a=b) (v:Position F) (i:Fin b):
    NamedD.subdivisionLabel F names positions b v i=
      NamedD.subdivisionLabel F names positions a v (Fin.cast eq_.symm i):=by
  subst b
  rfl

set_option exponentiation.threshold 4096 in
theorem physical_appendix:∀ᶠ N:ℕ in atTop,
    ∀(u:ℕ)(A:Type)(root:Fin N)(seed:Pins N→Bool)
      (names:Order (Variables root))(positions:Order (Position (F root seed)))
      (vlabel:Variables root→Word u A)(clabel:Fin (F root seed).length→Word u A)(k:ℕ),
    let a:=ar root seed
    let L:=level_ root seed
    let row:=NamedD.oldLabel (F root seed) names positions a
    let col:=NamedD.subdivisionLabel (F root seed) names positions a
    ∀name:Fin k≃Additional (h:=OrdinaryMenu.batches L a) (F root seed) row col,
    let freshSign:=fixed (F root seed) row col name
    let v:=L/131072-1
    let g:=chosenD root seed names positions vlabel clabel (retainedOrder v)
    Nat.clog 2 (Fintype.card (Nodes (host (F root seed) freshSign)))=L ∧
    (64^(v+1))^4000≤Fintype.card (Nodes (host (F root seed) freshSign)) ∧
    ∃z:WordRestriction.Source N (N/(128*64^(v+1))) (printedK N) v (Fin 64),
      N.sqrt/128≤N/(128*64^(v+1)) ∧
      N≤256*64^(v+1)*(N/(128*64^(v+1))) ∧
      (∀p,appendixOwner g (WordRestriction.pin z p)=z.words p.2) ∧
      ∀sign:Fin (N/(128*64^(v+1)))→Bool→Bool,
        ordinaryCount root freshSign (WordRestriction.assignment z sign)=
          ∏i,((sign i false).toNat+(sign i true).toNat):=by
  filter_upwards [appendix_original,levels_eventually,growing_room 38912,
    eventually_ge_atTop 2,
    MainSparse.clog_atTop.eventually (eventually_ge_atTop 200000)]
    with N source levels room large logs
  intro u A root seed names positions vlabel clabel k a L row col name freshSign v g
  have limits:=levels root seed
  have positive:0<L/131072:=by
    have h:=limits.2.1
    change 0<2*(L/131072) at h
    omega
  have retained:v+1=L/131072:=by omega
  have order:ar root seed=2*(v+1):=by
    change 2*(L/131072)=2*(v+1)
    rw [retained]
  have actual_clock:=completion_clock root seed names positions name limits.1
  have word:(64^(v+1))^4000≤Fintype.card (Nodes (host (F root seed) freshSign)):=by
    rw [retained]
    exact completion_word_bound root seed names positions name limits.1 large
  obtain ⟨z,count_,owned,value_⟩:=
    source u v A root seed names positions vlabel clabel (retainedOrder v) order
  have capacity:=room (64^(v+1)) (by positivity)
    (appendix_word_power root seed large logs order)
  exact ⟨actual_clock,word,z,count_,
    common_split_scale N (64^(v+1)) (by positivity) capacity.1,
    owned,value_ k freshSign⟩

end Paper7.OrdinaryMenuCore.Padded
#print axioms Paper7.OrdinaryMenuCore.Padded.old_label_transport
#print axioms Paper7.OrdinaryMenuCore.Padded.subdivision_label_transport
#print axioms Paper7.OrdinaryMenuCore.Padded.physical_appendix
