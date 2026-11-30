import Paper7.CircuitLanguageResidueHeaders
import Paper7.WordMultiTapeStreaming

/-! A list of consecutive physical views reconstructs the complete pair.
Segment lengths and bytes determine each segment, even at zero width. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueSegments
open NativeBinary WordSimulation.MultiTape ResiduePositions

def parts (raw : ℤ→Bool) (start : ℕ) : List ℕ→List (List Bool)
  | []=>[]
  | n::ns=>view raw start n::parts raw (start+n) ns

theorem joined (raw : ℤ→Bool) (a : ℕ) (lens : List ℕ) :
    (parts raw a lens).flatten=view raw a lens.sum:=by
  induction lens generalizing a with
  | nil=>rfl
  | cons n ns ih=>simp only [parts,List.flatten_cons,List.sum_cons,ih,view_append]

theorem separated (raw : ℤ→Bool) (a : ℕ) (xs : List (List Bool))
    (eq : view raw a xs.flatten.length=xs.flatten) :
    parts raw a (xs.map List.length)=xs:=by
  induction xs generalizing a with
  | nil=>rfl
  | cons u us ih=>
    obtain ⟨part,rest⟩:=view_split raw a u us.flatten eq
    simp only [List.map_cons,parts,part,ih _ rest]

def lens (s : Shape ℕ) (w t : ℕ):List ℕ:=
  let l:=at_ s w
  [l.size+1,s.d+1,s.a+1,s.a,s.b+1,s.b,s.c+1,s.c,s.n,s.n,w,t]
theorem total (s : Shape ℕ) (w t : ℕ) : (lens s w t).sum=(at_ s w).end_+t:=by
  simp only [lens,at_,positions,List.sum_cons,List.sum_nil];omega
theorem listing (raw : ℤ→Bool) (s : Shape ℕ) (w t : ℕ):
    let l:=at_ s w
    parts raw 0 (lens s w t)=[view raw 0 (l.size+1),view raw l.q (s.d+1),
      view raw l.ah (s.a+1),view raw l.av s.a,view raw l.bh (s.b+1),view raw l.bv s.b,
      view raw l.ch (s.c+1),view raw l.cv s.c,view raw l.y s.n,view raw l.z s.n,
      view raw l.cert w,view raw l.end_ t]:=by
  simp only [lens,parts,Nat.zero_add];rfl

def bytes (q aux : List Bool):=Fields.unary q.length++(q++aux)
def tape (q aux : List Bool):=Streaming.sym false (bytes q aux)
theorem full (q aux : List Bool):view (tape q aux) 0 (bytes q aux).length=bytes q aux:=by
  let xs:=bytes q aux
  rw [view_ofFn]
  trans List.ofFn xs.get
  · apply congrArg List.ofFn;funext j
    change Streaming.sym false xs (0+j.val:ℕ)=xs[j.val]
    rw [Nat.zero_add]
    have pos : ¬((j.val:ℤ)<0):=Int.not_lt.mpr (Int.natCast_nonneg _)
    simp only [Streaming.sym,if_neg pos,Int.toNat_natCast,List.getElem?_eq_getElem (show j.val<xs.length from j.isLt),Option.getD_some]
  · exact List.ofFn_get xs

theorem injective (q aux u proof_ : List Bool) (eq : bytes q aux=bytes u proof_) : q=u ∧ aux=proof_:=by
  have parse:=congrArg CircuitEncoding.Code.readUnary eq
  simp only [bytes,Fields.read_unary,Option.some.injEq,Prod.mk.injEq] at parse
  exact List.append_inj parse.2 parse.1

theorem value_view (raw : ℤ→Bool) (a h : ℕ) :
    ResidueGrammar.value (view raw a h)=ResidueSlices.number raw a h:=by
  rw [view_ofFn]
  exact congrArg (fun x:ReductionLanguages.Input=>FiniteThreshold.number x.2) (Fields.word_bits ⟨h,ResidueSlices.rawBits raw a h⟩)

theorem unary_length (n : ℕ) : (Fields.unary n).length=n+1:=by simp [Fields.unary]

end Paper7.CircuitLanguages.Preparation.ResidueSegments
#print axioms Paper7.CircuitLanguages.Preparation.ResidueSegments.separated

