import Paper7.DNNFOriginalPublicPackedParameters

/-! The ordinary counter program now leaves the two output values in
packed words, paying for every record that installs those output bits. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Packed.Hardware
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt Call Cell.Hardware

def flagsFee (t a : ℕ):=6*(10*bound t a+5)+1
def overhead_ (t a : ℕ):=overhead 8 (bound t a) 24

theorem parents (x y c d t a : ℕ) (hx : x+a≤t) (hy : y+a≤t) (hc : c<t) (hd : d<t) :
    ∀i,parameters x y c d t a i≤bound t a:=by
  intro i;apply (parent_cap x y c d t a hx hy hc hd i).trans
  rw [work_address];unfold bound;omega

theorem flag_call (x y c d t a : ℕ) (out : List RecordSource.Sym) (hx : x+a≤t) (hy : y+a≤t) (hc : c<t) (hd : d<t) :
    ∃u,u≤overhead_ t a+flagsFee t a ∧ Does (invoke Writer.copyPair flagArgs) (bank x y c d t a out) u
      (bank x y c d t a (out++Writer.file (flagMoves t a))) := by
  let p:=parameters x y c d t a
  let S:=firstBank t a out
  let dest:=firstBank t a (out++Writer.file (flagMoves t a))
  let n:=billing S.reg Writer.pairRefs
  have run_ : Does Writer.copyPair (loadedStore p flagArgs out) n dest:=by
    rw [flags_loaded]
    exact Writer.transmitted (flagAt t 2) (flagAt t 1) (maxAddress t a) (maxAddress t a+(a+1)) 0 out
  have cap (i : Fin 8) : S.reg i≤bound t a:=by fin_cases i <;> simp [S,firstBank,Writer.active,bound,work_address,flagAt,flagBase,flag_count] <;> omega
  have fee:=Compare.fee S.reg Writer.pairRefs (bound t a) cap
  rw [show Writer.pairRefs.length=6 by rfl] at fee
  obtain ⟨u,hu,exec⟩:=invocation Writer.copyPair flagArgs p out dest n (bound t a) 24 run_
    (parents x y c d t a hx hy hc hd) cap flag_fits
  exact ⟨u,hu.trans (Nat.add_le_add_left fee _),exec⟩

theorem series_call (x y c d t a : ℕ) (out : List RecordSource.Sym) (hx : x+a≤t) (hy : y+a≤t) (hc : c<t) (hd : d<t) :
    ∃u,u≤overhead_ t a+Writer.cost stride a (bound t a) ∧ Does (invoke (Writer.loop stride) digitsArgs) (bank x y c d t a out) u
      (bank x y c d t a (out++Writer.file ((List.range a).flatMap (digitMoves t a)))) := by
  let l:=payloadAt (startDigits t) 0 0
  let r:=payloadAt (startDigits t) 0 1
  let u:=maxAddress t a+1
  let v:=maxAddress t a+(a+2)
  let p:=parameters x y c d t a
  have bounds : l+a*stride≤bound t a ∧ r+a*stride≤bound t a ∧ u+a≤bound t a ∧ v+a≤bound t a:=by
    simp only [l,r,u,v,payloadAt,arena,startDigits,flagBase,stride,work_address,flag_count,digit_count,bound]
    constructor <;> omega
  obtain ⟨n,hn,ran⟩:=Writer.generated l r u v stride a (bound t a) out bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2
  let ps:=(List.range a).flatMap (digitMoves t a)
  let dst:=Writer.active (l+a*stride) (r+a*stride) (u+a) (v+a) 0 (out++Writer.file ps)
  have end_ : Writer.series l r u v stride a=ps:=finite_series t a
  rw [end_] at ran
  have matched : Does (Writer.loop stride) (loadedStore p digitsArgs out) n dst:=by rw [digits_loaded];exact ran
  have cap (i : Fin 8) : dst.reg i≤bound t a:=by fin_cases i <;> simp [dst,Writer.active] <;> omega
  obtain ⟨code,measured,execution⟩:=invocation (Writer.loop stride) digitsArgs p out dst n (bound t a) 24 matched
    (parents x y c d t a hx hy hc hd) cap digits_fit
  exact ⟨code,measured.trans (Nat.add_le_add_left hn _),execution⟩

def generate : Stmt RecordSource.Sym 15:=
  .seq Cell.Hardware.generate (.seq (invoke Writer.copyPair flagArgs) (invoke (Writer.loop stride) digitsArgs))
def cost (t a : ℕ):=Cell.Hardware.emitTime t a+2*overhead_ t a+flagsFee t a+Writer.cost stride a (bound t a)

theorem emits (x y c d t a : ℕ) (out : List RecordSource.Sym) (hx : x+a≤t) (hy : y+a≤t) (hc : c<t) (hd : d<t) :
    ∃n,n≤cost t a ∧ Does generate (bank x y c d t a out) n (bank x y c d t a (out++Compare.file (body_ x y c d t a))) := by
  let o1:=out++Compare.file (Cell.body x y c d t a)
  let o2:=o1++Writer.file (flagMoves t a)
  obtain ⟨f,hf,F⟩:=Cell.Hardware.emitted x y c d t a out hx hy hc hd
  obtain ⟨g,hg,G⟩:=flag_call x y c d t a o1 hx hy hc hd
  obtain ⟨h,hh,H⟩:=series_call x y c d t a o2 hx hy hc hd
  have path:=Does.seq F (Does.seq G H)
  have output : o2++Writer.file ((List.range a).flatMap (digitMoves t a))=out++Compare.file (body_ x y c d t a):=by
    simp [o2,o1,Writer.file,body_,moves,Flat.Scatter.program,Compare.add_file,List.append_assoc]
  rw [output] at path
  exact ⟨_,by unfold cost;omega,path⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Packed.Hardware
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Packed.Hardware.emits
