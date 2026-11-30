import Paper7.OrdinaryMenuPaddedDSource
import Paper7.OrdinaryMenuPaddedOwners
import Paper7.OrdinaryMenuPaddedDWordSize

/-! The Appendix D source premise is discharged by the actual original
graph chooser. Its retained coordinates are the source's supplied order. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded
open DefinitionalCNF CNFCloning OrdinaryPermissions PhysicalCells TwoPrinted
open OrdinaryMenuPublic HeavyWords SourceUnions Filter
open scoped Classical Topology BigOperators

/-- The actual retained D levels are the first half of the printed word.
This is the ordinal map used by the original valuation schedule. -/
def retainedOrder (v:ℕ):DOrder v:=
  finSumFinEquiv.trans (finCongr (show (v+1)+(v+1)=2*(v+1) by omega))

theorem retainedOrder_first (v:ℕ) (i:Fin (v+1)):
    ((retainedOrder v) (.inl i)).val=i.val:=rfl

variable {N u v:ℕ} {A:Type} (root:Fin N) (seed:Pins N→Bool)
  (names:Order (Variables root)) (positions:Order (Position (F root seed)))
  (varNames:Variables root→Word u A) (clauses:Fin (F root seed).length→Word u A)
  (active:DOrder v)

def chosenD:Layouts u v A root seed where
  variableLabel:=varNames
  clauseLabel:=clauses
  oldLabel:=NamedD.oldLabel (F root seed) names positions (2*(v+1))
  subdivisionLabel:=NamedD.subdivisionLabel (F root seed) names positions (2*(v+1))
  activeOrder:=active

theorem chosen_collision:Collision (chosenD root seed names positions varNames clauses active) 3:=by
  intro z
  exact NamedD.collision (F root seed) names positions (2*(v+1))
    (core_degree root seed) (core_width root seed) z

variable {j:ℕ} (fixed:Fin j→Bool)
abbrev ordinaryCount (x:Ports N→Bool):ℕ:=
  Nat.card (OrdinaryMenuThreshold.Model (host (F root (TwoPrinted.signs x)) fixed))

theorem count_is_original (x:Ports N→Bool):
    ordinaryCount root fixed x=CopyCuts.countCNF root x:=by
  rw [ordinaryCount,value,Nat.card_eq_fintype_card]
  rfl

theorem same_incidence (x:Ports N→Bool):
    OrdinaryPermissions.incidences (host (F root seed) fixed)=
      OrdinaryPermissions.incidences (host (F root (TwoPrinted.signs x)) fixed):=by
  have eq:=TwoPrinted.fixed_host root seed x
  have left_:OrdinaryPermissions.incidences (rename (Sum.inl (β:=Fin j)) (F root seed))=
      OrdinaryPermissions.incidences (rename (Sum.inl (β:=Fin j)) (F root (TwoPrinted.signs x))):=by
    have h:=congrArg (List.map (List.map (Sum.inl (β:=Fin j)))) eq
    simpa only [OrdinaryPermissions.incidences,rename,List.map_map,Function.comp_def] using h
  simpa only [host,OrdinaryMenuThreshold.joined,OrdinaryPermissions.incidences,List.map_append] using
    congrArg (fun rows=>rows++OrdinaryPermissions.incidences
      (rename (Sum.inr (α:=Variables root)) (unitRows fixed))) left_

theorem appendix_original:∀ᶠ N:ℕ in atTop,∀(u v:ℕ)(A:Type)(root:Fin N)(seed:Pins N→Bool)
    (names:Order (Variables root))(positions:Order (Position (F root seed)))
    (varNames:Variables root→Word u A)(clauses:Fin (F root seed).length→Word u A)(active:DOrder v),
    ar root seed=2*(v+1)→
    let g:=chosenD root seed names positions varNames clauses active
    ∃z:WordRestriction.Source N (N/(128*64^(v+1))) (printedK N) v (Fin 64),
      N.sqrt/128≤N/(128*64^(v+1)) ∧
      (∀p,appendixOwner g (WordRestriction.pin z p)=z.words p.2) ∧
      ∀(j:ℕ)(fixed:Fin j→Bool)(sign:Fin (N/(128*64^(v+1)))→Bool→Bool),
        ordinaryCount root fixed (WordRestriction.assignment z sign)=
          ∏i,((sign i false).toNat+(sign i true).toNat):=by
  filter_upwards [eventual_ample 100 3,growing_room 38912,eventually_ge_atTop 2,
    MainSparse.clog_atTop.eventually (eventually_ge_atTop 101000000)] with N ample_ room large logs
  intro u v A root seed names positions varNames clauses active scheduled g
  letI:Nonempty (Fin (printedK N)):=Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies N)
  have collision:Collision g 3:=chosen_collision root seed names positions varNames clauses active
  have dim:cellCount v=64^(2*ar root seed):=by
    simp only [cellCount,DWord,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,scheduled,←pow_add]
    congr 1;omega
  have enough:20000*(cellCount v)^2*3≤wires root seed:=by rw [dim];exact ample_ root seed
  have cap:∀w,Fintype.card (Fin 64)^(v+1)*size (appendixOwner g) w≤19*P (N:=N) (K:=printedK N):=by
    intro w
    rw [Fintype.card_fin]
    exact d_nineteen g large logs 3 enough collision w
  have capacity:=room (64^(v+1)) (by positivity)
    (appendix_word_power root seed large (by omega) scheduled)
  have found:=single root (appendixOwner g) 19 cap (by decide) (by simpa only [Fintype.card_fin] using capacity.1)
  obtain ⟨z,ownership,count⟩:=found
  refine ⟨z,capacity.2,ownership,?_⟩
  intro j fixed sign
  rw [count_is_original]
  exact count sign

end Paper7.OrdinaryMenuCore.Padded
#print axioms Paper7.OrdinaryMenuCore.Padded.chosen_collision
#print axioms Paper7.OrdinaryMenuCore.Padded.same_incidence
#print axioms Paper7.OrdinaryMenuCore.Padded.appendix_original
