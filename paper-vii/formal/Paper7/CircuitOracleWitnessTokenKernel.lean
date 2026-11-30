import Paper7.CircuitOracleCounterState

namespace Paper7.CircuitLanguages.Relativized.WitnessTokens
inductive Token where
  | copy (bit : Bool)
  | choose

def plain (xs : Word):List Token:=xs.map .copy
def mode (s : Word):=s.head?
def permitted (m : Option Bool) (b : Bool):Bool:=match m with | none=>true | some a=>decide (b=a)
def pair (m : Option Bool):Word:=[permitted m false,permitted m true]
def render : List Token→Word→Word
  | [],_=>[]
  | .copy b::xs,s=>b::render xs s
  | .choose::xs,s=>pair s.head?++render xs s.tail
def width_ : List Token→ℕ
  | []=>0 | .copy _::xs=>width_ xs | .choose::xs=>width_ xs+1
def footprint : List Token→ℕ
  | []=>0 | .copy _::xs=>footprint xs+1 | .choose::xs=>footprint xs+2
def flags : List Token→Word:=List.flatMap (fun t=>match t with | .copy _=>[false] | .choose=>[true,false])

theorem width_append (xs ys : List Token):width_ (xs++ys)=width_ xs+width_ ys:=by
  induction xs with
  | nil=>simp [width_]
  | cons t xs ih=>
    cases t with
    | copy b=>exact ih
    | choose=>change width_ (xs++ys)+1=width_ xs+1+width_ ys;rw [ih];omega
theorem size_append (xs ys : List Token):footprint (xs++ys)=footprint xs+footprint ys:=by
  induction xs with | nil=>simp [footprint] | cons t xs ih=>cases t <;>simp only [List.cons_append,footprint,ih] <;>omega
theorem flag_append (xs ys : List Token):flags (xs++ys)=flags xs++flags ys:=List.flatMap_append
theorem rendered (xs ys : List Token) (s : Word):render (xs++ys) s=render xs s++render ys (s.drop (width_ xs)):=by
  induction xs generalizing s with
  | nil=>simp [render,width_]
  | cons t xs ih=>
    cases t with
    | copy b=>simp only [List.cons_append,render,width_,ih]
    | choose=>
      rw [List.cons_append,render,render,ih,List.append_assoc]
      cases s with | nil=>simp only [List.tail_nil,List.drop_nil] | cons a s=>rfl

theorem trimmed (xs : List Token) (s : Word):render xs s=render xs (s.take (width_ xs)):=by
  induction xs generalizing s with
  | nil=>rfl
  | cons t xs ih=>
    cases t with
    | copy b=>change b::render xs s=b::render xs (s.take (width_ xs));rw [←ih]
    | choose=>cases s with | nil=>rfl | cons b s=>change pair (some b)++render xs s=pair (some b)++render xs (s.take (width_ xs));rw [←ih]

theorem prefix_fixed (xs : List Token) (s a : Word) (enough:width_ xs=s.length):render xs (s++a)=render xs s:=by
  rw [trimmed xs (s++a),enough,List.take_left]

theorem render_length (xs : List Token) (s : Word):(render xs s).length=footprint xs:=by
  induction xs generalizing s with
  | nil=>rfl
  | cons t xs ih=>
    cases t with
    | copy b=>change (b::render xs s).length=footprint xs+1;rw [List.length_cons,ih]
    | choose=>change (permitted s.head? false::permitted s.head? true::render xs s.tail).length=footprint xs+2;rw [List.length_cons,List.length_cons,ih]
theorem flags_length (xs : List Token):(flags xs).length=footprint xs:=by
  induction xs with
  | nil=>rfl
  | cons t xs ih=>
    cases t with
    | copy b=>change (false::flags xs).length=footprint xs+1;rw [List.length_cons,ih]
    | choose=>change (true::false::flags xs).length=footprint xs+2;rw [List.length_cons,List.length_cons,ih]

theorem plain_render (s xs : Word):render (plain xs) s=xs:=by induction xs with | nil=>rfl | cons a xs ih=>change a::(render (plain xs) s)=a::xs;rw [ih]
theorem plain_width (xs : Word):width_ (plain xs)=0:=by induction xs with | nil=>rfl | cons a xs ih=>exact ih
theorem plain_size (xs : Word):footprint (plain xs)=xs.length:=by simpa only [plain_render] using (render_length (plain xs) []).symm
theorem plain_flags (xs : Word):flags (plain xs)=List.replicate xs.length false:=by
  induction xs with | nil=>rfl | cons a xs ih=>change false::flags (plain xs)=List.replicate (xs.length+1) false;rw [ih,List.replicate_succ]


end Paper7.CircuitLanguages.Relativized.WitnessTokens

namespace Paper7.CircuitLanguages.Relativized.WitnessScript

def encode (q mask : Word):Word:=q.flatMap (fun b=>[true,b])++(false::mask)
theorem block_at {α β : Type} (xs : List α) (f : α→List β) (R : ℕ) (same:∀a∈xs,(f a).length=R)
    (r j : ℕ) (hr:r<xs.length) (hj:j<R):(xs.flatMap f)[r*R+j]?=(f xs[r])[j]?:=by
  induction xs generalizing r with
  | nil=>simp at hr
  | cons a xs ih=>
    rw [List.flatMap_cons]
    cases r with
    | zero=>simpa only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero] using
        List.getElem?_append_left (l₁:=f a) (l₂:=xs.flatMap f) (show j<(f a).length from (same a (List.mem_cons_self ..)) ▸ hj)
    | succ r=>
      have bound:r<xs.length:=Nat.lt_of_succ_lt_succ hr
      have eq:((r+1)*R+j)-(f a).length=r*R+j:=by rw [same a (List.mem_cons_self ..),Nat.succ_mul];omega
      rw [List.getElem?_append_right (by rw [same a (List.mem_cons_self ..),Nat.succ_mul];omega),eq,ih (fun i hi=>same i (List.mem_cons_of_mem _ hi)) _ bound]
      rfl


end Paper7.CircuitLanguages.Relativized.WitnessScript
#print axioms Paper7.CircuitLanguages.Relativized.WitnessTokens.prefix_fixed
#print axioms Paper7.CircuitLanguages.Relativized.WitnessScript.block_at
