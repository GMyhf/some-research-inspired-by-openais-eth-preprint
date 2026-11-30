import Paper7.NativeValueChoiceBudgets

/-! Canonical rows encode each bounded exponent vector exactly once,
even with no modes or zero budget. This removes multiplicity from
binary guesses before the genuine summand multiplicity is counted. -/
noncomputable section
namespace Paper7.NativeValueOracle.ChoiceGrid
open NativeDfsControl NativeDfsControl.Files
open scoped BigOperators
variable {α:Type} (G:Grid α)

theorem unary (p t:ℕ) (fits:t≤p):List.ofFn (fun j:Fin p=>decide (j.val<t))=code p t:=by
  apply List.ext_getElem
  · simp only [List.length_ofFn,code,List.length_append,List.length_replicate];omega
  · intro j hj hk;rw [List.getElem_ofFn];unfold code
    by_cases early:j<t
    · rw [List.getElem_append_left (by simpa only [List.length_replicate] using early),List.getElem_replicate,decide_eq_true early]
    · rw [List.getElem_append_right (by simpa only [List.length_replicate] using Nat.le_of_not_gt early),List.getElem_replicate,decide_eq_false early]

def write (a:α) (z:Fin (G.rows a)→ℕ):Fin (N G a)→Bool:=fun i=>
  let q:=finProdFinEquiv.symm i
  decide (q.2.val<z q.1)
def digits (v:Guess G):List ℕ:=List.ofFn (fun j=>value G ⟨v,j⟩)

theorem written (a:α) (z:Fin (G.rows a)→ℕ) (j:Fin (G.rows a)) (fit:z j≤G.cols a):
    word G ⟨⟨a,write G a z⟩,j⟩=code (G.cols a) (z j):=by
  unfold word row write;simp only [Equiv.symm_apply_apply];exact unary _ _ fit

theorem recovered (a:α) (z:Fin (G.rows a)→ℕ) (j:Fin (G.rows a)) (fit:z j≤G.cols a):
    value G ⟨⟨a,write G a z⟩,j⟩=z j:=by
  unfold value;rw [written G a z j fit,hits_code,List.length_replicate]

theorem good (a:α) (z:Fin (G.rows a)→ℕ) (fit:∀i,z i≤G.cols a):All G ⟨a,write G a z⟩:=by
  intro j;unfold canonical;rw [recovered G a z j (fit j),written G a z j (fit j)];exact decide_eq_true rfl

theorem value_le (u:At G):value G u≤G.cols u.1.1:=by
  have cap (xs:Files.Word):(Padding.hits xs).length≤xs.length:=by
    induction xs with
    | nil=>rfl
    | cons b xs ih=>cases b <;>simp [Padding.hits,List.flatMap_cons] at ih ⊢ <;>omega
  exact (cap (word G u)).trans_eq List.length_ofFn

theorem unique (v:Guess G) (all_:All G v):write G v.1 (fun i=>value G ⟨v,i⟩)=v.2:=by
  funext j;let addr:=finProdFinEquiv.symm j
  have saved:word G ⟨v,addr.1⟩=code (G.cols v.1) (value G ⟨v,addr.1⟩):=of_decide_eq_true (all_ addr.1)
  have same:word G ⟨⟨v.1,write G v.1 (fun i=>value G ⟨v,i⟩)⟩,addr.1⟩=word G ⟨v,addr.1⟩:=
    (written G _ _ _ (value_le G ⟨v,addr.1⟩)).trans saved.symm
  have at_:=List.ofFn_inj.mp same
  have pos:finProdFinEquiv (addr.1,addr.2)=j:=finProdFinEquiv.apply_symm_apply j
  have h:=congrFun at_ addr.2
  unfold row at h
  dsimp only at h
  rwa [pos] at h

end Paper7.NativeValueOracle.ChoiceGrid
#print axioms Paper7.NativeValueOracle.ChoiceGrid.unique
