import Paper7.AlgebraPermissionFourPhysical

/-! Simultaneous realization of the hard identity, the two unimodular
ordinary matrices, and the charged graph-only evaluator on the exact
floor((N-1)/24) physical grid. -/
namespace Paper7.PermissionBalancedMinor
open Finset HCSwitch CopyCuts PermissionBalancedFour PermissionFourTables PermissionFourPhysical
  PermissionFourDeterminant PermissionBridgeReach PermissionBridgeCycles PermissionBridgeChargedTerminal
open scoped Classical
variable {N k K:ℕ}(S:Blocks (Fin k) (Fin N))(C:Fin N×Fin N→Bool)

def sideBits (c:Bool)(x:Fin k→Bool)(e:{e:CopyCuts.Edge N//C e.val=c}):Bool:=decide (route S x e.val.val.1=e.val.val.2)

theorem halves (x y:Fin k→Bool)(e:CopyCuts.Edge N):graph S C x y e=
    if t:C e.val=true then sideBits S C true y ⟨e,t⟩ else sideBits S C false x ⟨e,Bool.eq_false_iff.mpr t⟩:=by
  by_cases h:C e.val=true <;> simp [graph,table,sideBits,h]

theorem side_injective (mixed:∀b c,∃h j,label S C b h j=c)(c:Bool):Function.Injective (sideBits S C c):=by
  intro x y eq;funext b
  obtain ⟨h,j,color⟩:=mixed b c
  let p:=directed S b (h,j)
  have ne_:(localArc (h,j)).1≠(localArc (h,j)).2:=(by decide:∀r:Bool×Fin 3,(localArc r).1≠(localArc r).2) _
  let e:CopyCuts.Edge N:=⟨p,decide_eq_true (different S b ne_)⟩
  have equal:decide (route S x p.1=p.2)=decide (route S y p.1=p.2):=congrFun eq ⟨e,color⟩
  have same:x b=h ↔ y b=h:=((uses S x b h j).symm.trans (decide_eq_decide.mp equal)).trans (uses S y b h j)
  cases h <;> cases hx:x b <;> cases hy:y b <;> simp_all

theorem accepted (root:Fin N)(copy:Fin K)(x y:Fin k→Bool)(large:2≤N):
    (physical root (ports S C copy x y)).answer=some (countCNF root (ports S C copy x y)):=by
  let G:=table S C x y
  have on (u v:Fin N)(arc:G u v=true):edge S u v:=by
    change (if _ then decide (route S y u=v) else decide (route S x u=v))=true at arc
    split at arc
    next=>rw [←of_decide_eq_true arc];exact (supports S _).mpr (route_shape S y) u
    next=>rw [←of_decide_eq_true arc];exact (supports S _).mpr (route_shape S x) u
  have outer(u:Fin N)(out:Other S u):G u (S.tour u)=true:=by
    simp only [G,table,connector S x u out,connector S y u out,decide_true,ite_self]
  have yes:PermissionBridgeTerminal.evaluate G root=some (Nat.card (PermissionBridgeCycles.Cycles G)):=by
    apply PermissionBridgeRing.complete G root ⟨S.tour,S.spanning⟩ S.port S.next_in _ _ (by decide)
    · intro u v live;have h:=on u v live
      by_cases o:Other S u
      · exact Or.inr (h.2.2.2 o)
      · simp only [Other,not_forall,not_and_or,not_not] at o
        obtain ⟨b,at0|at1|at2⟩:=o
        · rcases h.1 b at0 with e|e
          · exact Or.inl ⟨b,0,1,at0,e⟩
          · exact Or.inl ⟨b,0,2,at0,e⟩
        · rcases h.2.1 b at1 with e|e
          · exact Or.inl ⟨b,1,2,at1,e⟩
          · exact Or.inl ⟨b,1,3,at1,e⟩
        · rcases h.2.2.1 b at2 with e|e
          · exact Or.inl ⟨b,2,3,at2,e⟩
          · exact Or.inl ⟨b,2,1,at2,e⟩
    · intro u out;exact outer u (fun b=>⟨out b 0,out b 1,out b 2⟩)
  have computed:(physical root (ports S C copy x y)).answer=some (Nat.card (PermissionBridgeCycles.Cycles G)):=by
    rw [physical_eq,graph_read _ _ _ _ _ large];exact yes
  exact computed.trans (congrArg some (PermissionBridgeChargedTerminal.sound root _ large _ computed))

variable (root:Fin N)(copy:Fin K)
theorem original (large:2≤N)(bal:Balanced C):
    ∃(fit:4*quota N≤N)(σ:Equiv.Perm (Fin N)),
    let T:=ring fit σ
    (∀c,Function.Injective (sideBits T C c)) ∧
    (∀x y,hardCount root copy (table T C x y)=if x=y then 1 else 0) ∧
    (∀d,(matrix T C root copy d).det=1) ∧
    (∀(F:Type) [Field F] (d:Bool),((Int.castRingHom F).mapMatrix (matrix T C root copy d)).rank=2^quota N) ∧
    ∀x y,(physical root (ports T C copy x y)).answer=some (countCNF root (ports T C copy x y)) ∧
      (physical root (ports T C copy x y)).gates≤budget N K:=by
  obtain ⟨fit,σ,pick,off⟩:=PermissionBalancedFour.original C bal
  let T:=ring fit σ
  have mixed(b:Fin (quota N))(c:Bool):∃h j,label T C b h j=c:=by
    let left:=label T C b false (pick b false)
    let right:=label T C b true (pick b true)
    have ne:left≠right:=off b
    by_cases same:left=c
    · exact ⟨false,pick b false,same⟩
    · have single:∀l r c:Bool,l≠r → l≠c → r=c:=by decide
      exact ⟨true,pick b true,single left right c ne same⟩
  exact ⟨fit,σ,side_injective T C mixed,fun x y=>PermissionFourPhysical.hard T C root copy x y large mixed,
    fun d=>determinant T C root copy d large mixed,
    fun _ _ d=>full_rank _ (determinant T C root copy d large mixed),
    fun x y=>⟨accepted T C root copy x y large,price root _⟩⟩

#print axioms side_injective
#print axioms accepted
#print axioms original
end Paper7.PermissionBalancedMinor
