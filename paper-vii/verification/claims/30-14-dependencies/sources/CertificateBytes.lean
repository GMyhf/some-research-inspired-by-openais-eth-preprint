import FullCloneCertificate

/-! Certificate data is a separate explicit input. This unary format is
deliberately simple; it is not a claim of a leanest encoding or a TM clock. -/
namespace Paper7.DiagonalFrontend.CertificateBytes
open FullCloneCertificate

def numbers (xs : List Nat) : List Bool :=
  xs.flatMap (fun n=>List.replicate n true ++ [false])

def readNumbers : Nat → List Bool → Option (List Nat × List Bool)
  | 0, bs => some ([],bs)
  | k+1, bs => do
    let (n,tail) ← QueryFrame.widthPrefix bs
    let (rest,suffix) ← readNumbers k tail
    return (n::rest,suffix)

theorem numbers_roundtrip (xs : List Nat) (suffix : List Bool) :
    readNumbers xs.length (numbers xs ++ suffix)=some (xs,suffix) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have fmt : numbers (x::xs) ++ suffix =
        List.replicate x true ++ (false :: (numbers xs ++ suffix)) := by
      simp [numbers,List.append_assoc]
    rw [fmt]
    simp [readNumbers,QueryFrame.prefix_read,ih]

def pack (raw : List Bool) (c : Certificate) : List Bool :=
  QueryFrame.frame raw (numbers c.fibers ++ numbers c.carrier)

def parse (input : List Bool) (n h : Nat) : Option (List Bool × Certificate) := do
  let (raw, cert) ← QueryFrame.split input
  let (x, tail) ← readNumbers h cert
  let (y, last_) ← readNumbers (n+h) tail
  if last_.isEmpty then some (raw,⟨x,y⟩) else none

theorem unpack (raw : List Bool) (c : Certificate) (n h : Nat)
    (a : c.fibers.length=h) (b : c.carrier.length=n+h) :
    parse (pack raw c) n h=some (raw,c) := by
  have one := numbers_roundtrip c.fibers (numbers c.carrier)
  rw [a] at one
  have two := numbers_roundtrip c.carrier []
  rw [b,List.append_nil] at two
  cases c
  simp [parse,pack,QueryFrame.exact,one,two]

#print axioms numbers_roundtrip
#print axioms unpack
end Paper7.DiagonalFrontend.CertificateBytes
