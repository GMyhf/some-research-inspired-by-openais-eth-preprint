import Paper7.MainUniformRecordBatch
import Paper7.MainUniformMeasurementEncoding

/-! A compositional ordinary writer for polynomial expressions. Each operation
records its right subtree size, so its two earlier operands have explicit
addresses in the postorder stream. Leaf coordinates retain their actual
primary input index or the two words of the rational scalar. -/
noncomputable section
namespace Paper7.MainUniform.Postfix
open NativeDfsControl NativeDfsControl.Files Numbers Labels Records
open scoped BigOperators Polynomial

inductive Arg where
  | input (i:ℕ)
  | rational (n d:Word)
  deriving DecidableEq

def Arg.file:Arg→Word
  | .input i=>pair [false] (tally i)
  | .rational n d=>pair [true] (pair n d)

def Arg.dag:Arg→Dag.Atom
  | .input i=>.input i
  | .rational n d=>.literal n d

inductive Token (J:ℕ) where
  | leaf (v:Fin J→Arg)
  | op (mul:Bool) (right:ℕ)

def Token.file:Token J→Word
  | .leaf v=>pair [false] (serial (List.ofFn (Arg.file∘v)))
  | .op b n=>pair [true] (pair [b] (tally n))

inductive Term (J:ℕ) where
  | atom (v:Fin J→Arg)
  | binary (mul:Bool) (left right:Term J)

namespace Term
def tokens:Term J→List (Token J)
  | .atom v=>[.leaf v]
  | .binary b l r=>l.tokens++r.tokens++[.op b r.tokens.length]
def count (a:Term J):ℕ:=a.tokens.length
def payload (a:Term J):Word:=serial (a.tokens.map Token.file)
def file (a:Term J):Word:=pair (tally a.count) a.payload

theorem positive (a:Term J):0<a.count:=by cases a <;>simp [count,tokens]
theorem leaf_data (v:Fin J→Arg):(.atom v:Term J).payload=box (Token.file (.leaf v)):=by simp [payload,tokens,serial]
theorem op_data (b:Bool) (l r:Term J):(Term.binary b l r).payload=l.payload++(r.payload++box (Token.file (.op (J:=J) b r.count))):=by
  simp only [payload,tokens,List.map_append,List.map_singleton,serial,List.flatMap_append,List.flatMap_singleton,List.append_assoc,count]

def folded (times:Bool) (seed:Term J) (xs:List (Term J)):Term J:=xs.foldl (.binary times) seed

theorem fold_tokens (times:Bool) (seed:Term J) (xs:List (Term J)):
    (folded times seed xs).tokens=seed.tokens++xs.flatMap (fun x=>x.tokens++[.op times x.count]):=by
  induction xs generalizing seed with
  | nil=>simp [folded]
  | cons x xs ih=>change (folded times (.binary times seed x) xs).tokens=_
                  rw [ih];simp only [tokens,List.flatMap_cons,List.append_assoc,count,List.cons_append,List.nil_append]

theorem fold_count (times:Bool) (seed:Term J) (xs:List (Term J)):
    (folded times seed xs).count=seed.count+(xs.map (fun x=>x.count+1)).sum:=by
  simp only [count,fold_tokens,List.length_append,List.length_flatMap,List.length_singleton]

theorem fold_payload (times:Bool) (seed:Term J) (xs:List (Term J)):
    (folded times seed xs).payload=seed.payload++xs.flatMap (fun x=>x.payload++box (Token.file (.op (J:=J) times x.count))):=by
  induction xs generalizing seed with
  | nil=>simp [folded]
  | cons x xs ih=>change (folded times (.binary times seed x) xs).payload=_
                  rw [ih,op_data];simp only [List.flatMap_cons,List.append_assoc]

end Term

theorem opbytes {α:Type} (s:α→Word) (J:α→ℕ) (b:α→Bool) (n:α→ℕ) (flag:Computes s (fun x=>[b x])) (len:N s n):
    Computes s (fun x=>box (Token.file (.op (J:=J x) (b x) (n x)))):=
  box_ ((constant s [true]).computes.both (flag.both len))

theorem atom_ {α:Type} (s:α→Word) (J:α→ℕ) (v:(x:α)→Fin (J x)→Arg) (n:N s J)
    (item:Computes (fun z:Σx,Fin (J x)=>pair (s z.1) (tally z.2.val)) (fun z=>(v z.1 z.2).file)):
    Computes s (fun x=>(Term.atom (v x)).file):=by
  have data_:=table s J (fun x j=>(v x j).file) n item
  have hdr:Computes s (fun x=>Token.file (Token.leaf (v x))):=(constant s [false]).computes.both data_
  have body:=box_ hdr
  exact ((const s 1).both body).congr (fun x=>by simp only [Term.file,Term.leaf_data,Function.comp_apply];rfl)

theorem binary_ {α:Type} (s:α→Word) (J:α→ℕ) (b:α→Bool) (l r:(x:α)→Term (J x)) (flag:Computes s (fun x=>[b x]))
    (left:Computes s (fun x=>(l x).file)) (right:Computes s (fun x=>(r x).file)):
    Computes s (fun x=>(Term.binary (b x) (l x) (r x)).file):=by
  have op:=opbytes s J b (fun x=>(r x).count) flag right.first
  have len:=plus (plus left.first right.first) (const s 1)
  apply (len.both (left.second.append (right.second.append op))).congr
  intro x;simp only [Term.file,Term.op_data,Term.count,Term.tokens,List.length_append,List.length_singleton]

theorem tallies (xs:List ℕ):(xs.map tally).flatten=tally xs.sum:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp only [List.map_cons,List.flatten_cons,ih,List.sum_cons,tally,List.replicate_add]

theorem fold_ {α:Type} (s:α→Word) (J n:α→ℕ) (b:α→Bool) (seed:(x:α)→Term (J x)) (xs:(x:α)→Fin (n x)→Term (J x))
    (size:N s n) (flag:Computes s (fun x=>[b x])) (init:Computes s (fun x=>(seed x).file))
    (items:Computes (fun z:Σx,Fin (n x)=>pair (s z.1) (tally z.2.val)) (fun z=>(xs z.1 z.2).file)):
    Computes s (fun x=>(Term.folded (b x) (seed x) (List.ofFn (xs x))).file):=by
  let row:=fun z:Σx,Fin (n x)=>pair (s z.1) (tally z.2.val)
  have old:Computes row (s∘Sigma.fst):=(copy row).computes.first
  have ops:=opbytes row (J∘Sigma.fst) (b∘Sigma.fst) (fun z=>(xs z.1 z.2).count) (old.then_ (flag.reindex Sigma.fst)) items.first
  let chunk:=fun (x:α) (i:Fin (n x))=>(xs x i).payload++box (Token.file (.op (J:=J x) (b x) (xs x i).count))
  have payload:=joined_ s n chunk size (items.second.append ops)
  let height:=fun (x:α) (i:Fin (n x))=>(xs x i).count+1
  have count:=joined_ s n (fun x i=>tally (height x i)) size (plus items.first (const row 1))
  have h:N s (fun x=>((List.ofFn (xs x)).map (fun a=>a.count+1)).sum):=by
    apply count.congr;intro x;rw [←tallies];simp only [List.map_ofFn,Function.comp_def,height]
  apply ((plus init.first h).both (init.second.append payload)).congr
  intro x;simp only [Term.file,Term.fold_count,Term.fold_payload,List.flatMap_def,List.map_ofFn,Function.comp_def,chunk]
end Paper7.MainUniform.Postfix
#print axioms Paper7.MainUniform.Postfix.binary_
#print axioms Paper7.MainUniform.Postfix.fold_
