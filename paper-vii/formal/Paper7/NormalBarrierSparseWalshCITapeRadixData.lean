import Paper7.NormalBarrierQuotientWalshTransform

/-! Sequential stable partition of records with rotating binary keys.
Every input record has a delimiter, its little-endian key, another
delimiter, and its payload. A pass emits at most two symbols per
input symbol and preserves the order within each selected class. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TapeRadix
abbrev Glyph := Bool×Bool
abbrev Record_ := List Bool×List Bool
def tag : Glyph := (true,false)
def fence : Glyph := (true,true)
def letter (b : Bool) : Glyph := (false,b)
def bits (xs : List Bool) := xs.map letter
def row (r : Record_) := tag::bits r.1++[fence]++bits r.2
def file (xs : List Record_) := xs.flatMap row
def first (r : Record_) := r.1.headD false
def rotate (r : Record_) : Record_ := match r.1 with
  | []=>r
  | x::xs=>(xs++[x],r.2)

inductive Phase | take | key | data_ | skip deriving DecidableEq, Inhabited
structure Move where
  phase : Phase
  a : Option Glyph
  b : Option Glyph
  deriving DecidableEq

def atom (side : Bool) (p : Phase) : Glyph→Move
  | (true,false)=>⟨.take,none,none⟩
  | (true,true)=>if p=.key then ⟨.data_,some (letter side),some fence⟩ else ⟨.skip,none,none⟩
  | (false,b)=>match p with
    | .take=>if b=side then ⟨.key,some tag,none⟩ else ⟨.skip,none,none⟩
    | .key=>⟨.key,some (letter b),none⟩
    | .data_=>⟨.data_,some (letter b),none⟩
    | .skip=>⟨.skip,none,none⟩

def stream (side : Bool) (p : Phase) : List Glyph→Phase×List Glyph
  | []=>(p,[])
  | x::xs=>let a:=atom side p x;let v:=stream side a.phase xs;(v.1,a.a.toList++a.b.toList++v.2)

theorem stream_append (s : Bool) (p : Phase) (xs ys : List Glyph) :
    stream s p (xs++ys)=let a:=stream s p xs;let b:=stream s a.1 ys;(b.1,a.2++b.2) := by
  induction xs generalizing p with | nil=>rfl | cons x xs ih=>simp [stream,ih,List.append_assoc]

theorem bit_stream (s : Bool) (p : Phase) (ok : p≠.take) (xs : List Bool) :
    stream s p (bits xs)=(p,if p=.skip then [] else bits xs) := by
  induction xs with
  | nil=>simp [stream,bits]
  | cons x xs ih=>
    cases p <;> simp_all [stream,bits,atom,letter]

theorem one (s : Bool) (p : Phase) (b : Bool) (key data_ : List Bool) :
    stream s p (row (b::key,data_))=
      if b=s then (.data_,row (rotate (b::key,data_))) else (.skip,[]) := by
  change stream s p (tag::letter b::(bits key++[fence]++bits data_))=_
  rw [List.append_assoc]
  cases b <;> cases s <;> simp (disch:=decide) [stream,tag,letter,atom,stream_append,bit_stream,fence,row,rotate,List.append_assoc]
  all_goals simp [bits,letter]

def selected (s : Bool) (xs : List Record_) := (xs.filter (fun r=>first r==s)).map rotate
def pass (xs : List Record_) := selected false xs++selected true xs

theorem selected_cons (s : Bool) (r : Record_) (xs : List Record_) : selected s (r::xs)=if first r=s then rotate r::selected s xs else selected s xs := by
  by_cases e:first r=s <;> simp [selected,e]

theorem file_cons (r : Record_) (xs : List Record_) : file (r::xs)=row r++file xs:=rfl

theorem emitted (s : Bool) (p : Phase) (xs : List Record_) (nonempty : ∀r∈xs,r.1≠[]) :
    (stream s p (file xs)).2=file (selected s xs) := by
  induction xs generalizing p with
  | nil=>rfl
  | cons r xs ih=>
    obtain ⟨key,data_⟩:=r
    cases key with
    | nil=>exact (nonempty ([],data_) (by simp) rfl).elim
    | cons b key=>
      have tail_:=fun r (h:r∈xs)=>nonempty r (List.mem_cons_of_mem _ h)
      change (stream s p (row (b::key,data_)++file xs)).2=_
      rw [stream_append,one]
      rw [selected_cons]
      change (if b=s then (Phase.data_,row (rotate (b::key,data_))) else (Phase.skip,[])).2++_=_
      cases b <;> cases s <;> simp [first,ih _ tail_,file_cons]

theorem row_size (r : Record_) : (row (rotate r)).length=(row r).length := by
  rcases r with ⟨key,data_⟩;cases key <;> simp [row,rotate,bits,Nat.add_comm,Nat.add_left_comm]

theorem pass_size (xs : List Record_) : (file (pass xs)).length=(file xs).length := by
  have aux : ∀ys:List Record_,(file (selected false ys)).length+(file (selected true ys)).length=(file ys).length := by
    intro ys;induction ys with
    | nil=>rfl
    | cons r rs ih=>cases h:first r <;> simp [selected_cons,h,file_cons,row_size] <;> omega
  simpa only [pass,file,List.flatMap_append,List.length_append] using aux xs

end Paper7.NormalBarrier.SparseWalshCI.TapeRadix
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeRadix.emitted
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeRadix.pass_size
