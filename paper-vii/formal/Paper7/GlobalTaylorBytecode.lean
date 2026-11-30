import Paper7.GlobalTaylorPrintedRows
import Paper7.NativeBinaryPaddedCodec

/-! The finite compiler writes postfix programs with tagged, fixed-width
binary records. Variable, previous-component and within-row reference
addresses are distinct. Reading records recovers every opcode and literal. -/
namespace Paper7.GlobalTaylor.Printed
open TreeDescent WordSimulation NativeJetBinaryPower
open scoped Classical

inductive Token where
  | add | mul | input (i:ℕ) | old (i degree:ℕ) | earlier (degree:ℕ) | lit (q:ℚ)
abbrev Triple:=ℕ×ℕ×ℕ
def fields:Token→Triple
  | .add=>(0,0,0) | .mul=>(1,0,0) | .input i=>(2,i,0) | .old i k=>(3,i,k) | .earlier k=>(4,k,0)
  | .lit q=>(if q.num<0 then 6 else 5,q.num.natAbs,q.den)
def parse (z:Triple):Token:=match z.1 with
  | 0=>.add | 1=>.mul | 2=>.input z.2.1 | 3=>.old z.2.1 z.2.2 | 4=>.earlier z.2.1
  | 5=>.lit (mkRat z.2.1 z.2.2) | _=>.lit (mkRat (-(z.2.1:ℤ)) z.2.2)

theorem parse_fields (t:Token):parse (fields t)=t:=by
  cases t with
  | add|mul|input _|old _ _|earlier _=>rfl
  | lit q=>
    by_cases h:q.num<0
    · simp only [fields,if_pos h,parse];congr 1
      rw [Int.natCast_natAbs,abs_of_neg h,neg_neg,Rat.mkRat_self]
    · simp only [fields,if_neg h,parse];congr 1
      rw [Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt h),Rat.mkRat_self]

def put (w:ℕ) (t:Token):List Bool:=
    BitStream.low 3 (fields t).1 []++BitStream.low w (fields t).2.1 []++BitStream.low w (fields t).2.2 []
def field (bs:List Bool) (start size:ℕ):ℕ:=NativeJetBinaryPower.exponent (((bs.drop start).take size).reverse)
def get (w:ℕ) (bs:List Bool):Token:=parse (field bs 0 3,field bs 3 w,field bs (3+w) w)
def Fits (w:ℕ) (t:Token):Prop:=(fields t).2.1<2^w ∧ (fields t).2.2<2^w

theorem put_size (w:ℕ) (t:Token):(put w t).length=3+2*w:=by simp [put,BitStream.low_length];omega

theorem recovered (w:ℕ) (t:Token) (fit:Fits w t) (tail:List Bool):get w (put w t++tail)=t:=by
  have label:(fields t).1<2^3:=by cases t <;>simp [fields];split <;>decide
  have block (a b c:ℕ):
      let s:=BitStream.low 3 a []++BitStream.low w b []++BitStream.low w c []++tail
      field s 0 3=a%2^3 ∧ field s 3 w=b%2^w ∧ field s (3+w) w=c%2^w:=by
    let A:=BitStream.low 3 a [];let B:=BitStream.low w b [];let C:=BitStream.low w c []
    have la:A.length=3:=BitStream.low_length ..;have lb:B.length=w:=BitStream.low_length ..
    have lc:C.length=w:=BitStream.low_length ..
    change field (A++B++C++tail) 0 3=_ ∧ field (A++B++C++tail) 3 w=_ ∧ field (A++B++C++tail) (3+w) w=_
    simp only [field,List.drop_zero,List.append_assoc]
    have ac:(C++tail).take B.length=C:=by rw [lb,←lc,List.take_left]
    rw [←la,List.take_left,List.drop_left,←lb,List.take_left,←List.drop_drop,List.drop_left,List.drop_left,ac,la,lb]
    exact ⟨padded_value ..,padded_value ..,padded_value ..⟩
  have b:=block (fields t).1 (fields t).2.1 (fields t).2.2
  change parse _=_
  change field (put w t++tail) 0 3=_ ∧ field (put w t++tail) 3 w=_ ∧ field (put w t++tail) (3+w) w=_ at b
  rw [b.1,b.2.1,b.2.2,Nat.mod_eq_of_lt label,Nat.mod_eq_of_lt fit.1,Nat.mod_eq_of_lt fit.2,parse_fields]

def atom {m n d:ℕ}:TreeDescent.Wire ℚ (Addr (Fin m) n d)→Token
  | .inr q=>.lit q
  | .inl (.inl (.inl i))=>.input i.val
  | .inl (.inl (.inr (i,k)))=>.old i.val k.val
  | .inl (.inr k)=>.earlier k.val

def post {m n d:ℕ}:Expr ℚ (Addr (Fin m) n d)→List Token→List Token
  | .atom a,after=>atom a::after
  | .binary o a b,after=>post a (post b ((match o with | .add=>Token.add | .mul=>Token.mul)::after))

theorem post_count {m n d:ℕ} (e:Expr ℚ (Addr (Fin m) n d)) (tail:List Token):(post e tail).length=2*e.ops+1+tail.length:=by
  induction e generalizing tail with
  | atom=>simp [post,Expr.ops];omega
  | binary o a b ihA ihB=>cases o <;>simp only [post,ihA,ihB,List.length_cons,Expr.ops] <;>omega

def file (w:ℕ) (code:List Token):List Bool:=code.flatMap (put w)
def fetch (w:ℕ) (bs:List Bool):ℕ→List Token
  | 0=>[]
  | n+1=>get w bs::fetch w (bs.drop (3+2*w)) n

theorem file_length (w:ℕ) (code:List Token):(file w code).length=code.length*(3+2*w):=by
  induction code with
  | nil=>simp [file]
  | cons a t ih=>change (put w a++file w t).length=_;rw [List.length_append,put_size,ih,List.length_cons,Nat.add_one_mul t.length (3+2*w)];omega

theorem fetch_file (w:ℕ) (code:List Token) (fit:∀c∈code,Fits w c):fetch w (file w code) code.length=code:=by
  induction code with
  | nil=>rfl
  | cons a t ih=>
    change get w (put w a++file w t)::fetch w ((put w a++file w t).drop (3+2*w)) t.length=a::t
    rw [recovered w a (fit _ (by simp)),←put_size w a,List.drop_left,ih (fun c h=>fit c (by simp [h]))]

end Paper7.GlobalTaylor.Printed
#print axioms Paper7.GlobalTaylor.Printed.fetch_file
