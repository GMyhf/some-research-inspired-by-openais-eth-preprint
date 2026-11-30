import Paper7.DNNFExplicitCircuitRecords
import Paper7.DNNFOriginalBitWriter

/-! Compact binary fields for the four-coordinate graph and its actual
three-field NAND rows. Both files carry their own row count. -/
namespace Paper7.DNNF.Explicit.CompactFile
open BitStream

def segment (C : Codec X) : Prop:=∀x t,C.bits x++t=C.put x t
theorem product_segment {A : Codec X} {B : Codec Y} (a:segment A) (b:segment B):segment (A.pair B):=by
  rintro ⟨x,y⟩ t
  change A.put x (B.bits y)++t=A.put x (B.put y t)
  rw [←a x, List.append_assoc,b,a]

def encode (C : Codec X) (rs : List X):=header.bits rs.length++rs.flatMap C.bits
def getRows (C : Codec X):ℕ→List Bool→Option (List X×List Bool)
  | 0,xs=>some ([],xs)
  | n+1,xs=>do
    let (r,xs)←C.parse xs
    let (rs,t)←getRows C n xs
    return (r::rs,t)
def decode (C : Codec X) (xs : List Bool):=do let (n,t)←header.parse xs;getRows C n t
theorem get_rows (C : Codec X) (a:segment C) (rs : List X) (t : List Bool):
    getRows C rs.length (rs.flatMap C.bits++t)=some (rs,t):=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,getRows]
    rw [a r _,C.parse_put]
    simp [ih]
theorem decoded (C : Codec X) (a:segment C) (rs : List X) (t : List Bool):
    decode C (encode C rs++t)=some (rs,t):=by
  rw [encode,List.append_assoc,decode,OrdinaryFile.Writer.header_append,Codec.parse_put]
  exact get_rows C a rs t

def numbers:=header.pair header
def edge:Codec Printed.Edge:=numbers.pair numbers
def triple:CircuitFile.Record≃ℕ×ℕ×ℕ where
  toFun r:=(r.tag,r.first,r.second)
  invFun p:=⟨p.1,p.2.1,p.2.2⟩
  left_inv r:=by cases r;rfl
  right_inv p:=rfl
def row:Codec CircuitFile.Record:=(header.pair numbers).via triple

theorem numbers_segment:segment numbers:=product_segment OrdinaryFile.Writer.header_append OrdinaryFile.Writer.header_append
theorem edge_segment:segment edge:=product_segment numbers_segment numbers_segment
theorem row_segment:segment row:=fun r=>product_segment OrdinaryFile.Writer.header_append numbers_segment (triple r)
theorem edge_bits (a b c d : ℕ):edge.bits ((a,b),(c,d))=
    header.bits a++(header.bits b++(header.bits c++header.bits d)):=by
  simp only [OrdinaryFile.Writer.header_append];rfl
theorem row_bits (a b c : ℕ):row.bits ⟨a,b,c⟩=header.bits a++(header.bits b++header.bits c):=by
  simp only [OrdinaryFile.Writer.header_append];rfl

end Paper7.DNNF.Explicit.CompactFile
#print axioms Paper7.DNNF.Explicit.CompactFile.decoded
