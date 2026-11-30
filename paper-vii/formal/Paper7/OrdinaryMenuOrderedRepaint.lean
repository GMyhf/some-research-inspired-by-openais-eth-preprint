import Paper7.OrdinaryMenuOrderedPins
import Paper7.OrdinaryMenuPermissionCloneChart

/-! Row-by-row dependence in the actual signed permission tape. All old
rows and the binary half of every permission gate have fixed signs. The
second clone stamps the old rows and adds sign-independent links. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedRepaint
open DefinitionalCNF OrdinaryPermissions GlobalParityOrderedPermissions GlobalParityClauseStamp
open GlobalParityWeightedPositions GlobalParityFinalIncidences GlobalParitySecondTargets
open scoped Classical

variable {X I : Type}

theorem block_at (q : I→X) (w s t : I→Bool) (xs : List I) (r : ℕ)
    (agree : ∀j : Fin xs.length,j.val*2=r→s xs[j]=t xs[j]) :
    (xs.flatMap (fun i=>gates (q i) i (w i) (s i)))[r]?=
    (xs.flatMap (fun i=>gates (q i) i (w i) (t i)))[r]? := by
  induction xs generalizing r with
  | nil => rfl
  | cons a as ih =>
    cases r with
    | zero =>
      have h : s a=t a := agree ⟨0,Nat.zero_lt_succ _⟩ rfl
      change some [(Sum.inr a,s a)]=some [(Sum.inr a,t a)]
      rw [h]
    | succ r =>
      cases r with
      | zero => rfl
      | succ r =>
        apply ih r
        intro j h
        exact agree ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩ (by change (j.val+1)*2=r+1+1;omega)

theorem flat {k : ℕ} (o : I≃Fin k) (g : I→CNF X) :
    flatten_ o g=(List.ofFn o.symm).flatMap g := by
  simp only [flatten_,List.flatMap_def,List.map_ofFn,Function.comp_def]

theorem raw {k : ℕ} (o : I≃Fin k) (A : CNF X) (q : I→X) (w s t : I→Bool) (r : ℕ)
    (agree : ∀i,OrderedPins.slot o A i=r→s i=t i) :
    (body o A q w s)[r]?=(body o A q w t)[r]? := by
  let old:=rename (Sum.inl (β:=I)) A
  have len : old.length=A.length:=List.length_map _
  by_cases h : r<old.length
  · unfold body
    rw [List.getElem?_append_left h,List.getElem?_append_left h]
  · have ge : old.length≤r:=by omega
    unfold body
    rw [List.getElem?_append_right ge,List.getElem?_append_right ge,flat,flat]
    apply block_at q w s t _ _
    intro j eq
    let u : Fin k:=⟨j.val,by simpa only [List.length_ofFn] using j.isLt⟩
    change s ((List.ofFn o.symm)[j.val])=t ((List.ofFn o.symm)[j.val])
    rw [List.getElem_ofFn]
    apply agree
    change A.length+(o (o.symm u)).val*2=r
    rw [Equiv.apply_symm_apply];dsimp only [u];omega

def signsOf (F : CNF X) := F.map (List.map Prod.snd)

theorem renamed {Y : Type} (f : X→Y) (F : CNF X) : signsOf (rename f F)=signsOf F := by
  simp [signsOf,rename,List.map_map,Function.comp_def]

theorem stamped (l : Clause X) (n : ℕ) : (row n l).map Prod.snd=l.map Prod.snd := by
  induction l generalizing n with
  | nil => rfl
  | cons x l ih => change x.2::(row (n+1) l).map Prod.snd=x.2::l.map Prod.snd;rw [ih]

theorem tagged (F : CNF X) (n j : ℕ) :
    signsOf ((tag List.length j F).map (fun z=>row (n+z.1) z.2))=signsOf F := by
  induction F generalizing j with
  | nil => rfl
  | cons c F ih =>
    change (row (n+j) c).map Prod.snd::signsOf ((tag List.length (j+c.length) F).map _)=c.map Prod.snd::signsOf F
    rw [stamped,ih]

theorem signs_printed {V : Type} [Fintype V] [DecidableEq V] (F : CNF V) :
    signsOf (rename Fin.val (indexed F))=signsOf F++signsOf (List.ofFn (occ F)).flatten := by
  rw [PermissionCloneChart.spelling]
  change List.map _ (content 0 (rename (fun _ : V=>0) F) ++ _)=_
  rw [List.map_append]
  exact congrArg₂ List.append ((tagged _ 0 0).trans (renamed _ F)) rfl

theorem append_slot {Y : Type} (a b t : List Y) (i : ℕ) (len : a.length=b.length) (eq : a[i]?=b[i]?) :
    (a++t)[i]?=(b++t)[i]? := by
  by_cases h : i<a.length
  · rw [List.getElem?_append_left h,List.getElem?_append_left (len ▸ h),eq]
  · have ha : a.length ≤ i :=by omega
    rw [List.getElem?_append_right ha,List.getElem?_append_right (len ▸ ha),len]

theorem clause {Y : Type} {a b : Clause Y}
    (names : a.map Prod.fst=b.map Prod.fst) (signs : a.map Prod.snd=b.map Prod.snd) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at names
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at names signs
      exact congrArg₂ List.cons (Prod.ext names.1 signs.1) (ih names.2 signs.2)

theorem option_clause {Y : Type} (a b : Option (Clause Y))
    (names : a.map (List.map Prod.fst)=b.map (List.map Prod.fst))
    (signs : a.map (List.map Prod.snd)=b.map (List.map Prod.snd)) : a=b := by
  cases a <;> cases b <;> simp_all only [Option.map_some,Option.map_none,Option.some.injEq,reduceCtorEq]
  exact clause names signs

theorem same_row {V : Type} [Fintype V] [DecidableEq V] {F G : CNF V} (i : ℕ)
    (same : incidences F=incidences G) (input : F[i]?=G[i]?) :
    (rename Fin.val (indexed F))[i]?=(rename Fin.val (indexed G))[i]? := by
  apply option_clause
  · simpa only [incidences,List.getElem?_map] using congrArg (fun xs=>xs[i]?) (PermissionCloneChart.index_shape same)
  · have len : (signsOf F).length=(signsOf G).length := by
      simpa only [signsOf,incidences,List.length_map] using congrArg List.length same
    have equal : (signsOf F)[i]?=(signsOf G)[i]? := by simp only [signsOf,List.getElem?_map,input]
    have actual : (signsOf (rename Fin.val (indexed F)))[i]?=(signsOf (rename Fin.val (indexed G)))[i]? := by
      rw [signs_printed,signs_printed,PermissionIncidences.links same]
      exact append_slot _ _ _ i len equal
    simpa only [signsOf,List.getElem?_map] using actual

end Paper7.OrdinaryMenuPublic.OrderedRepaint
#print axioms Paper7.OrdinaryMenuPublic.OrderedRepaint.raw
#print axioms Paper7.OrdinaryMenuPublic.OrderedRepaint.same_row
