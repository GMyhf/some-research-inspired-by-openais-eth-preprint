import Paper7.DNNFOriginalPublicPrefixFilter
import Paper7.DNNFOriginalPublicRawWrite

/-! One forward pass measures both original headers and then emits the
preorder. Width measurement is done on the same physical parser counter
used to skip the original bits of each subsequent name or literal. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.PrefixFile
open OrdinarySource BitStream WordSimulation WordSimulation.MultiTape CounterCode Stmt Call SourceTape SourceTape.BagSource
open DefinitionalCNF

def scan : Raw.Input→Stmt (Option Bool) (4+2+1)
  | .digit=>.inc (parent 2 (2 : Fin 4))
  | .slot=>.inc (child 4 (1 : Fin 2))
  | .bit b=>Raw.program kernel (.bit b)

def state (mode : Raw.Mode) (a n w : ℕ) (out : List (Option Bool)):=Raw.running mode 0 a (store n w out)

theorem digit (a n w : ℕ) (out : List (Option Bool)) :
    Does (scan .digit) (state .tree a n w out) 1 (state .tree (a+1) n w out):=by
  let S:=state .tree a n w out
  have inc_ : Does (scan .digit) S 1 (S.set (parent 2 (2 : Fin 4)) (S.reg (parent 2 (2 : Fin 4))+1)):=Does.inc .. 
  simpa only [S,state,Raw.running,at_parent,set_parent,show Raw.params Raw.Mode.tree.index 0 a 2=a from rfl,Raw.width_set] using inc_

theorem slot (a n w : ℕ) (out : List (Option Bool)) :
    Does (scan .slot) (state .tree a n w out) 1 (state .tree a n (w+1) out):=by
  let S:=state .tree a n w out
  have inc_ : Does (scan .slot) S 1 (S.set (child 4 (1 : Fin 2)) (S.reg (child 4 (1 : Fin 2))+1)):=Does.inc .. 
  have upd : (store n w out).set 1 (w+1)=store n (w+1) out:=by
    apply Store.mk.injEq .. |>.mpr;refine ⟨?_,rfl⟩;funext i;fin_cases i <;> rfl
  simpa only [S,state,Raw.running,at_child,set_child,show (store n w out).reg 1=w from rfl,upd] using inc_

theorem digits (a n w k : ℕ) (os : List (Option Bool)) :
    Fold.Pass scan (state .tree a n w os) (List.replicate k .digit) (2*k) (state .tree (a+k) n w os):=by
  induction k generalizing a with
  | zero=>simpa using Fold.Pass.nil (code:=scan) (state .tree a n w os)
  | succ k ih=>
    simpa only [List.replicate_succ,Nat.mul_succ,show a+1+k=a+(k+1) from by omega,show (1+1)+2*k=2*k+2 from by omega] using
      Fold.Pass.cons (digit a n w os) (ih (a+1))

theorem slots (a n w k : ℕ) (os : List (Option Bool)) :
    Fold.Pass scan (state .tree a n w os) (List.replicate k .slot) (2*k) (state .tree a n (w+k) os):=by
  induction k generalizing w with
  | zero=>simpa using Fold.Pass.nil (code:=scan) (state .tree a n w os)
  | succ k ih=>
    simpa only [List.replicate_succ,Nat.mul_succ,show w+1+k=w+(k+1) from by omega,show (1+1)+2*k=2*k+2 from by omega] using
      Fold.Pass.cons (slot a n w os) (ih (w+1))

theorem bit_trace (xs : List Bool) {s t : Store (Option Bool) (4+2+1)} {u : ℕ}
    (trace_ : Fold.Pass (Raw.program kernel) s (xs.map .bit) u t) : Fold.Pass scan s (xs.map .bit) u t:=by
  induction xs generalizing s u with
  | nil=>cases trace_;exact .nil _
  | cons x xs ih=>cases trace_ with | cons one rest=>exact .cons one (ih rest)

theorem token_bound (ps : List (Raw.Packet a)) : ps.length≤(ps.flatMap Raw.original).length:=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    have atLeast : 1≤(Raw.original p).length:=by cases p <;> simp [Raw.original]
    simp only [List.length_cons,List.flatMap_cons,List.length_append];omega

def payload (s : Shape (Fin m)) (F : CNF (Fin m)) := (sourceCodec (address m)).bits (s,F)
def cost (L a w : ℕ):=2*a+2*w+3*L+L*(7*a+30)

theorem passes (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let a:=addressWidth m
    let xs:=payload s F
    ∃u,u≤cost xs.length a w ∧ Fold.Pass scan (state .tree 0 0 0 []) (Raw.file a w xs) u
      (state .done a (preorder s).length w ((preorder s).map some)):=by
  let ps:=Raw.data s F
  let ys:=(ps.map Raw.tag).map Scan.Item.token
  have h:=filtered ys 0 w []
  have eq_ : ys.filterMap pick=preorder s:=from_raw s F
  simp only [eq_,Nat.zero_add,List.nil_append,ys,List.length_map] at h
  obtain ⟨t,ht,r⟩:=Raw.sequence_time kernel (Raw.legal s F) h
  have first_:=digits 0 0 0 (addressWidth m) []
  have second_:=slots (addressWidth m) 0 0 w []
  simp only [Nat.zero_add] at first_ second_
  have complete_:=((first_.join second_).join (bit_trace _ r))
  have orig : ps.flatMap Raw.original=payload s F:=Raw.actual s F
  rw [orig] at ht complete_
  have short:=token_bound ps
  rw [orig] at short
  have events:=(List.length_filterMap_le pick ys)
  rw [eq_] at events
  simp only [ys,List.length_map] at events
  refine ⟨_,?_,complete_⟩
  unfold cost;omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.PrefixFile
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.PrefixFile.passes
