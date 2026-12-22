module

/-!
η Spectral Weld Superoperator — constructive `Sixteen3` trilattice realization.

Zero imports, zero `sorry`, zero classical axioms (`propext`, `Classical.choice`, `Quot.sound`).
Realizes the Krein carrier, fundamental symmetry `J`, `η(A) = J * A * J`, metric absorption,
defective Jordan block `N`, bridge commutator `[P, N] = N ≠ 0`, parity split `FP / EP`,
Frobenius `μ ∘ δ = id`, non-commutative re-entry `Inc`, paraconsistent oscillation,
4-step winding to `complete`, and all 12 CLINK axes `⊢..⊡` on `CL8NK/FP` and `CL9NK/EP`.
-/

namespace Imscribing.EtaSpectralWeld

-- ============================================================================
-- 1. Carrier: SIXTEEN_3 and the Three Independent Orders
-- ============================================================================

structure Sixteen3 where
  hasN : Bool
  hasT : Bool
  hasF : Bool
  hasB : Bool
deriving Inhabited, BEq, DecidableEq, Repr

def none : Sixteen3 := ⟨false, false, false, false⟩
def all  : Sixteen3 := ⟨true, true, true, true⟩
def ofBelnap (n t f b : Bool) : Sixteen3 := ⟨n, t, f, b⟩
def ofMask (m : Nat) : Sixteen3 :=
  ⟨m % 2 == 1, m / 2 % 2 == 1, m / 4 % 2 == 1, m / 8 % 2 == 1⟩

def unmarked : Sixteen3 := ofBelnap false false false false
def onlyN    : Sixteen3 := ofBelnap true  false false false
def onlyT    : Sixteen3 := ofBelnap false true  false false
def onlyF    : Sixteen3 := ofBelnap false false true  false
def onlyB    : Sixteen3 := ofBelnap false false false true
def bothTF   : Sixteen3 := ofBelnap false true  true  false
def complete : Sixteen3 := ofBelnap true  true  true  true
def unifiedB : Sixteen3 := complete

-- Information order (≤_i): subset inclusion
def le_i (x y : Sixteen3) : Bool :=
  (!x.hasN || y.hasN) && (!x.hasT || y.hasT) &&
  (!x.hasF || y.hasF) && (!x.hasB || y.hasB)

def join_i (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN || y.hasN, x.hasT || y.hasT, x.hasF || y.hasF, x.hasB || y.hasB⟩

def meet_i (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN && y.hasN, x.hasT && y.hasT, x.hasF && y.hasF, x.hasB && y.hasB⟩

-- Truth order (≤_t): inclusion on T/B, reverse inclusion on N/F
def le_t (x y : Sixteen3) : Bool :=
  (!y.hasN || x.hasN) && (!x.hasT || y.hasT) &&
  (!y.hasF || x.hasF) && (!x.hasB || y.hasB)

def join_t (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN && y.hasN, x.hasT || y.hasT, x.hasF && y.hasF, x.hasB || y.hasB⟩

def meet_t (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN || y.hasN, x.hasT && y.hasT, x.hasF || y.hasF, x.hasB && y.hasB⟩

-- Falsity order (≤_f): inclusion on F/B, reverse inclusion on N/T
def le_f (x y : Sixteen3) : Bool :=
  (!y.hasN || x.hasN) && (!y.hasT || x.hasT) &&
  (!x.hasF || y.hasF) && (!x.hasB || y.hasB)

def join_f (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN && y.hasN, x.hasT && y.hasT, x.hasF || y.hasF, x.hasB || y.hasB⟩

def meet_f (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN || y.hasN, x.hasT || y.hasT, x.hasF && y.hasF, x.hasB && y.hasB⟩

theorem onlyB_ne_complete : onlyB ≠ complete := by decide

theorem order_independence :
    (le_t onlyF unmarked = true ∧ le_i onlyF unmarked = false) ∧
    (le_i unmarked onlyF = true ∧ le_t unmarked onlyF = false) ∧
    (le_f onlyT unmarked = true ∧ le_i onlyT unmarked = false) ∧
    (le_t onlyF onlyT = true ∧ le_f onlyF onlyT = false) := by
  decide

theorem paraconsistent_no_explosion :
    join_i onlyT onlyF = bothTF ∧ bothTF ≠ unmarked ∧ bothTF ≠ complete := by
  decide

-- ============================================================================
-- 2. Parity Involution (≺ AREV), Negation/Held Closures, Polarized Semiring
-- ============================================================================

def liftNegation (x : Sixteen3) : Sixteen3 :=
  ⟨x.hasN, x.hasF, x.hasT, x.hasB⟩

def negationClosure (x : Sixteen3) : Sixteen3 :=
  join_i x (liftNegation x)

def nativeHeld : Sixteen3 := onlyB

def heldClosure (s : Sixteen3) : Sixteen3 :=
  join_i s nativeHeld

def hasC (x : Sixteen3) : Bool := x.hasT || x.hasF
def hasAny (x : Sixteen3) : Bool := x.hasN || x.hasT || x.hasF || x.hasB

-- Polarized Belnap multiplication lifted to Sixteen3:
-- onlyT = +1 (unit), onlyF = -1 (acts as liftNegation), unmarked = 0 (absorbing)
def mul16 (x y : Sixteen3) : Sixteen3 :=
  ⟨ (x.hasN && (y.hasN || hasC y)) || (y.hasN && (x.hasN || hasC x)),
    (x.hasT && y.hasT) || (x.hasF && y.hasF),
    (x.hasT && y.hasF) || (x.hasF && y.hasT),
    (x.hasB && hasAny y) || (y.hasB && hasAny x) ⟩

def sub16 (x y : Sixteen3) : Sixteen3 :=
  join_i x (liftNegation y)

private theorem sixteen3_mk_eq {n1 n2 t1 t2 f1 f2 b1 b2 : Bool}
    (hn : n1 = n2) (ht : t1 = t2) (hf : f1 = f2) (hb : b1 = b2) :
    Sixteen3.mk n1 t1 f1 b1 = Sixteen3.mk n2 t2 f2 b2 := by
  rw [hn, ht, hf, hb]

private theorem bool_or_assoc (a b c : Bool) : ((a || b) || c) = (a || (b || c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_mulN_assoc (an ac bn bc cn cc : Bool) :
    ((((an && (bn || bc)) || (bn && (an || ac))) && (cn || cc)) ||
      (cn && (((an && (bn || bc)) || (bn && (an || ac))) || (ac && bc)))) =
    ((an && (((bn && (cn || cc)) || (cn && (bn || bc))) || (bc && cc))) ||
      (((bn && (cn || cc)) || (cn && (bn || bc))) && (an || ac))) := by
  cases an <;> cases ac <;> cases bn <;> cases bc <;> cases cn <;> cases cc <;> rfl

private theorem bool_mulT_assoc (at_ af bt bf ct cf : Bool) :
    ((((at_ && bt) || (af && bf)) && ct) || (((at_ && bf) || (af && bt)) && cf)) =
    ((at_ && ((bt && ct) || (bf && cf))) || (af && ((bt && cf) || (bf && ct)))) := by
  cases at_ <;> cases af <;> cases bt <;> cases bf <;> cases ct <;> cases cf <;> rfl

private theorem bool_mulF_assoc (at_ af bt bf ct cf : Bool) :
    ((((at_ && bt) || (af && bf)) && cf) || (((at_ && bf) || (af && bt)) && ct)) =
    ((at_ && ((bt && cf) || (bf && ct))) || (af && ((bt && ct) || (bf && cf)))) := by
  cases at_ <;> cases af <;> cases bt <;> cases bf <;> cases ct <;> cases cf <;> rfl

private theorem bool_mulB_assoc (ab aa bb ba cb ca : Bool) :
    ((((ab && ba) || (bb && aa)) && ca) || (cb && (aa && ba))) =
    ((ab && (ba && ca)) || (((bb && ca) || (cb && ba)) && aa)) := by
  cases ab <;> cases aa <;> cases bb <;> cases ba <;> cases cb <;> cases ca <;> rfl

private theorem bool_mulN_distrib (an ac bn bc cn cc : Bool) :
    ((an && ((bn || cn) || (bc || cc))) || ((bn || cn) && (an || ac))) =
    (((an && (bn || bc)) || (bn && (an || ac))) ||
      ((an && (cn || cc)) || (cn && (an || ac)))) := by
  cases an <;> cases ac <;> cases bn <;> cases bc <;> cases cn <;> cases cc <;> rfl

private theorem bool_mulT_distrib (at_ af bt bf ct cf : Bool) :
    ((at_ && (bt || ct)) || (af && (bf || cf))) =
    (((at_ && bt) || (af && bf)) || ((at_ && ct) || (af && cf))) := by
  cases at_ <;> cases af <;> cases bt <;> cases bf <;> cases ct <;> cases cf <;> rfl

private theorem bool_mulF_distrib (at_ af bt bf ct cf : Bool) :
    ((at_ && (bf || cf)) || (af && (bt || ct))) =
    (((at_ && bf) || (af && bt)) || ((at_ && cf) || (af && ct))) := by
  cases at_ <;> cases af <;> cases bt <;> cases bf <;> cases ct <;> cases cf <;> rfl

private theorem bool_mulB_distrib (ab aa bb ba cb ca : Bool) :
    ((ab && (ba || ca)) || ((bb || cb) && aa)) =
    (((ab && ba) || (bb && aa)) || ((ab && ca) || (cb && aa))) := by
  cases ab <;> cases aa <;> cases bb <;> cases ba <;> cases cb <;> cases ca <;> rfl

theorem liftNegation_involutive (x : Sixteen3) : liftNegation (liftNegation x) = x := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem heldClosure_idempotent (s : Sixteen3) : heldClosure (heldClosure s) = heldClosure s := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem heldClosure_extensive (s : Sixteen3) : le_i s (heldClosure s) = true := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide

theorem join_i_comm (a b : Sixteen3) : join_i a b = join_i b a := by
  rcases a with ⟨an, at_, af, ab⟩
  rcases b with ⟨bn, bt, bf, bb⟩
  cases an <;> cases at_ <;> cases af <;> cases ab <;>
    cases bn <;> cases bt <;> cases bf <;> cases bb <;> rfl

theorem join_i_assoc (a b c : Sixteen3) : join_i (join_i a b) c = join_i a (join_i b c) := by
  apply sixteen3_mk_eq
  · exact bool_or_assoc a.hasN b.hasN c.hasN
  · exact bool_or_assoc a.hasT b.hasT c.hasT
  · exact bool_or_assoc a.hasF b.hasF c.hasF
  · exact bool_or_assoc a.hasB b.hasB c.hasB

private theorem join_i_swap4 (a b c d : Sixteen3) :
    join_i (join_i a b) (join_i c d) = join_i (join_i a c) (join_i b d) := by
  rw [join_i_assoc, ← join_i_assoc b c d, join_i_comm b c, join_i_assoc c b d, ← join_i_assoc]

theorem join_i_unmarked (a : Sixteen3) : join_i a unmarked = a := by
  rcases a with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem unmarked_join_i (a : Sixteen3) : join_i unmarked a = a := by
  rcases a with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem liftNegation_join_i (a b : Sixteen3) :
    liftNegation (join_i a b) = join_i (liftNegation a) (liftNegation b) := by
  rcases a with ⟨an, at_, af, ab⟩
  rcases b with ⟨bn, bt, bf, bb⟩
  cases an <;> cases at_ <;> cases af <;> cases ab <;>
    cases bn <;> cases bt <;> cases bf <;> cases bb <;> rfl

theorem mul16_comm (a b : Sixteen3) : mul16 a b = mul16 b a := by
  rcases a with ⟨an, at_, af, ab⟩
  rcases b with ⟨bn, bt, bf, bb⟩
  cases an <;> cases at_ <;> cases af <;> cases ab <;>
    cases bn <;> cases bt <;> cases bf <;> cases bb <;> rfl

theorem mul16_onlyT (a : Sixteen3) : mul16 a onlyT = a := by
  rcases a with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem onlyT_mul16 (a : Sixteen3) : mul16 onlyT a = a := by
  rcases a with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem mul16_onlyF (a : Sixteen3) : mul16 a onlyF = liftNegation a := by
  rcases a with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem onlyF_mul16 (a : Sixteen3) : mul16 onlyF a = liftNegation a := by
  rcases a with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem mul16_unmarked (a : Sixteen3) : mul16 a unmarked = unmarked := by
  rcases a with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem unmarked_mul16 (a : Sixteen3) : mul16 unmarked a = unmarked := by
  rcases a with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem liftNegation_mul16 (a b : Sixteen3) :
    liftNegation (mul16 a b) = mul16 (liftNegation a) b := by
  rcases a with ⟨an, at_, af, ab⟩
  rcases b with ⟨bn, bt, bf, bb⟩
  cases an <;> cases at_ <;> cases af <;> cases ab <;>
    cases bn <;> cases bt <;> cases bf <;> cases bb <;> rfl

theorem mul16_liftNegation (a b : Sixteen3) :
    mul16 a (liftNegation b) = liftNegation (mul16 a b) := by
  rcases a with ⟨an, at_, af, ab⟩
  rcases b with ⟨bn, bt, bf, bb⟩
  cases an <;> cases at_ <;> cases af <;> cases ab <;>
    cases bn <;> cases bt <;> cases bf <;> cases bb <;> rfl

private theorem hasC_mul16 (a b : Sixteen3) : hasC (mul16 a b) = (hasC a && hasC b) := by
  rcases a with ⟨an, at_, af, ab⟩
  rcases b with ⟨bn, bt, bf, bb⟩
  cases an <;> cases at_ <;> cases af <;> cases ab <;>
    cases bn <;> cases bt <;> cases bf <;> cases bb <;> rfl

private theorem hasAny_mul16 (a b : Sixteen3) : hasAny (mul16 a b) = (hasAny a && hasAny b) := by
  rcases a with ⟨an, at_, af, ab⟩
  rcases b with ⟨bn, bt, bf, bb⟩
  cases an <;> cases at_ <;> cases af <;> cases ab <;>
    cases bn <;> cases bt <;> cases bf <;> cases bb <;> rfl

private theorem hasC_join_i (a b : Sixteen3) : hasC (join_i a b) = (hasC a || hasC b) := by
  rcases a with ⟨an, at_, af, ab⟩
  rcases b with ⟨bn, bt, bf, bb⟩
  cases an <;> cases at_ <;> cases af <;> cases ab <;>
    cases bn <;> cases bt <;> cases bf <;> cases bb <;> rfl

private theorem hasAny_join_i (a b : Sixteen3) : hasAny (join_i a b) = (hasAny a || hasAny b) := by
  rcases a with ⟨an, at_, af, ab⟩
  rcases b with ⟨bn, bt, bf, bb⟩
  cases an <;> cases at_ <;> cases af <;> cases ab <;>
    cases bn <;> cases bt <;> cases bf <;> cases bb <;> rfl

theorem mul16_assoc (a b c : Sixteen3) : mul16 (mul16 a b) c = mul16 a (mul16 b c) := by
  have hCab : hasC (mul16 a b) = (hasC a && hasC b) := hasC_mul16 a b
  have hCbc : hasC (mul16 b c) = (hasC b && hasC c) := hasC_mul16 b c
  have hAab : hasAny (mul16 a b) = (hasAny a && hasAny b) := hasAny_mul16 a b
  have hAbc : hasAny (mul16 b c) = (hasAny b && hasAny c) := hasAny_mul16 b c
  apply sixteen3_mk_eq
  · change ((((a.hasN && (b.hasN || hasC b)) || (b.hasN && (a.hasN || hasC a))) && (c.hasN || hasC c)) ||
        (c.hasN && (((a.hasN && (b.hasN || hasC b)) || (b.hasN && (a.hasN || hasC a))) || hasC (mul16 a b)))) =
      ((a.hasN && (((b.hasN && (c.hasN || hasC c)) || (c.hasN && (b.hasN || hasC b))) || hasC (mul16 b c))) ||
        (((b.hasN && (c.hasN || hasC c)) || (c.hasN && (b.hasN || hasC b))) && (a.hasN || hasC a)))
    rw [hCab, hCbc]
    exact bool_mulN_assoc a.hasN (hasC a) b.hasN (hasC b) c.hasN (hasC c)
  · exact bool_mulT_assoc a.hasT a.hasF b.hasT b.hasF c.hasT c.hasF
  · exact bool_mulF_assoc a.hasT a.hasF b.hasT b.hasF c.hasT c.hasF
  · change ((((a.hasB && hasAny b) || (b.hasB && hasAny a)) && hasAny c) ||
        (c.hasB && hasAny (mul16 a b))) =
      ((a.hasB && hasAny (mul16 b c)) ||
        (((b.hasB && hasAny c) || (c.hasB && hasAny b)) && hasAny a))
    rw [hAab, hAbc]
    exact bool_mulB_assoc a.hasB (hasAny a) b.hasB (hasAny b) c.hasB (hasAny c)

theorem mul16_join_i_left (a b c : Sixteen3) :
    mul16 a (join_i b c) = join_i (mul16 a b) (mul16 a c) := by
  have hCbc : hasC (join_i b c) = (hasC b || hasC c) := hasC_join_i b c
  have hAbc : hasAny (join_i b c) = (hasAny b || hasAny c) := hasAny_join_i b c
  apply sixteen3_mk_eq
  · change ((a.hasN && ((b.hasN || c.hasN) || hasC (join_i b c))) || ((b.hasN || c.hasN) && (a.hasN || hasC a))) =
      (((a.hasN && (b.hasN || hasC b)) || (b.hasN && (a.hasN || hasC a))) ||
        ((a.hasN && (c.hasN || hasC c)) || (c.hasN && (a.hasN || hasC a))))
    rw [hCbc]
    exact bool_mulN_distrib a.hasN (hasC a) b.hasN (hasC b) c.hasN (hasC c)
  · exact bool_mulT_distrib a.hasT a.hasF b.hasT b.hasF c.hasT c.hasF
  · exact bool_mulF_distrib a.hasT a.hasF b.hasT b.hasF c.hasT c.hasF
  · change ((a.hasB && hasAny (join_i b c)) || ((b.hasB || c.hasB) && hasAny a)) =
      (((a.hasB && hasAny b) || (b.hasB && hasAny a)) ||
        ((a.hasB && hasAny c) || (c.hasB && hasAny a)))
    rw [hAbc]
    exact bool_mulB_distrib a.hasB (hasAny a) b.hasB (hasAny b) c.hasB (hasAny c)

theorem mul16_join_i_right (a b c : Sixteen3) :
    mul16 (join_i a b) c = join_i (mul16 a c) (mul16 b c) := by
  rw [mul16_comm (join_i a b) c, mul16_join_i_left c a b, mul16_comm c a, mul16_comm c b]

-- ============================================================================
-- 3. Krein Carrier (KreinVec, Mat), Fundamental Symmetry J, Indefinite Form
-- ============================================================================

-- ⊢ Dimensionality: 2-sector Krein carrier over Sixteen3 (2 sectors × 4 Belnap coordinates)
structure KreinVec where
  c0 : Sixteen3
  c1 : Sixteen3
deriving Inhabited, BEq, DecidableEq, Repr

def KreinVec.coord (v : KreinVec) (i : Fin 2) : Sixteen3 :=
  if i.val == 0 then v.c0 else v.c1

def kreinDim : Nat := 2

theorem dim_two : kreinDim = 2 := rfl

structure Mat where
  a00 : Sixteen3
  a01 : Sixteen3
  a10 : Sixteen3
  a11 : Sixteen3
deriving Inhabited, BEq, DecidableEq, Repr

private theorem kreinVec_mk_eq {x1 x2 y1 y2 : Sixteen3} (h0 : x1 = x2) (h1 : y1 = y2) :
    KreinVec.mk x1 y1 = KreinVec.mk x2 y2 := by
  rw [h0, h1]

private theorem mat_mk_eq {a00 a00' a01 a01' a10 a10' a11 a11' : Sixteen3}
    (h00 : a00 = a00') (h01 : a01 = a01') (h10 : a10 = a10') (h11 : a11 = a11') :
    Mat.mk a00 a01 a10 a11 = Mat.mk a00' a01' a10' a11' := by
  rw [h00, h01, h10, h11]

def kreinZero : KreinVec := ⟨unmarked, unmarked⟩

def matZero : Mat := ⟨unmarked, unmarked, unmarked, unmarked⟩
def matOne  : Mat := ⟨onlyT, unmarked, unmarked, onlyT⟩

def matAdd (A B : Mat) : Mat :=
  ⟨join_i A.a00 B.a00, join_i A.a01 B.a01, join_i A.a10 B.a10, join_i A.a11 B.a11⟩

def matNeg (A : Mat) : Mat :=
  ⟨liftNegation A.a00, liftNegation A.a01, liftNegation A.a10, liftNegation A.a11⟩

def matSub (A B : Mat) : Mat :=
  matAdd A (matNeg B)

def matT (A : Mat) : Mat :=
  ⟨A.a00, A.a10, A.a01, A.a11⟩

def matMul (A B : Mat) : Mat :=
  ⟨ join_i (mul16 A.a00 B.a00) (mul16 A.a01 B.a10),
    join_i (mul16 A.a00 B.a01) (mul16 A.a01 B.a11),
    join_i (mul16 A.a10 B.a00) (mul16 A.a11 B.a10),
    join_i (mul16 A.a10 B.a01) (mul16 A.a11 B.a11) ⟩

def matVec (A : Mat) (x : KreinVec) : KreinVec :=
  ⟨ join_i (mul16 A.a00 x.c0) (mul16 A.a01 x.c1),
    join_i (mul16 A.a10 x.c0) (mul16 A.a11 x.c1) ⟩

private theorem mat_dot_assoc (a b x y z w u v : Sixteen3) :
    join_i (mul16 (join_i (mul16 a x) (mul16 b z)) u)
           (mul16 (join_i (mul16 a y) (mul16 b w)) v) =
    join_i (mul16 a (join_i (mul16 x u) (mul16 y v)))
           (mul16 b (join_i (mul16 z u) (mul16 w v))) := by
  rw [mul16_join_i_right, mul16_join_i_right]
  rw [mul16_join_i_left, mul16_join_i_left]
  rw [mul16_assoc a x u, mul16_assoc b z u, mul16_assoc a y v, mul16_assoc b w v]
  exact join_i_swap4 _ _ _ _

theorem matMul_assoc (A B C : Mat) : matMul (matMul A B) C = matMul A (matMul B C) := by
  apply mat_mk_eq
  · exact mat_dot_assoc A.a00 A.a01 B.a00 B.a01 B.a10 B.a11 C.a00 C.a10
  · exact mat_dot_assoc A.a00 A.a01 B.a00 B.a01 B.a10 B.a11 C.a01 C.a11
  · exact mat_dot_assoc A.a10 A.a11 B.a00 B.a01 B.a10 B.a11 C.a00 C.a10
  · exact mat_dot_assoc A.a10 A.a11 B.a00 B.a01 B.a10 B.a11 C.a01 C.a11

theorem matVec_matMul (A B : Mat) (x : KreinVec) :
    matVec (matMul A B) x = matVec A (matVec B x) := by
  apply kreinVec_mk_eq
  · exact mat_dot_assoc A.a00 A.a01 B.a00 B.a01 B.a10 B.a11 x.c0 x.c1
  · exact mat_dot_assoc A.a10 A.a11 B.a00 B.a01 B.a10 B.a11 x.c0 x.c1

theorem matMul_matOne (A : Mat) : matMul A matOne = A := by
  apply mat_mk_eq
  · change join_i (mul16 A.a00 onlyT) (mul16 A.a01 unmarked) = A.a00
    rw [mul16_onlyT, mul16_unmarked, join_i_unmarked]
  · change join_i (mul16 A.a00 unmarked) (mul16 A.a01 onlyT) = A.a01
    rw [mul16_unmarked, mul16_onlyT, unmarked_join_i]
  · change join_i (mul16 A.a10 onlyT) (mul16 A.a11 unmarked) = A.a10
    rw [mul16_onlyT, mul16_unmarked, join_i_unmarked]
  · change join_i (mul16 A.a10 unmarked) (mul16 A.a11 onlyT) = A.a11
    rw [mul16_unmarked, mul16_onlyT, unmarked_join_i]

theorem matOne_matMul (A : Mat) : matMul matOne A = A := by
  apply mat_mk_eq
  · change join_i (mul16 onlyT A.a00) (mul16 unmarked A.a10) = A.a00
    rw [onlyT_mul16, unmarked_mul16, join_i_unmarked]
  · change join_i (mul16 onlyT A.a01) (mul16 unmarked A.a11) = A.a01
    rw [onlyT_mul16, unmarked_mul16, join_i_unmarked]
  · change join_i (mul16 unmarked A.a00) (mul16 onlyT A.a10) = A.a10
    rw [unmarked_mul16, onlyT_mul16, unmarked_join_i]
  · change join_i (mul16 unmarked A.a01) (mul16 onlyT A.a11) = A.a11
    rw [unmarked_mul16, onlyT_mul16, unmarked_join_i]

-- ⊣ Topology: fundamental symmetry J = diag(onlyT, onlyF), self-adjoint involution
def J : Mat := ⟨onlyT, unmarked, unmarked, onlyF⟩

theorem J_selfadjoint : matT J = J := rfl

theorem J_sq_one : matMul J J = matOne := rfl

-- Indefinite Krein form [x, y] = x₀*y₀ − x₁*y₁ in polarized Sixteen3
def krein (x y : KreinVec) : Sixteen3 :=
  sub16 (mul16 x.c0 y.c0) (mul16 x.c1 y.c1)

def e₁ : KreinVec := ⟨onlyT, unmarked⟩
def e₂ : KreinVec := ⟨unmarked, onlyT⟩
def e_null : KreinVec := ⟨onlyT, onlyT⟩

theorem e₁_zero : e₁.coord 0 = onlyT := rfl
theorem e₁_one  : e₁.coord 1 = unmarked := rfl
theorem e₂_zero : e₂.coord 0 = unmarked := rfl
theorem e₂_one  : e₂.coord 1 = onlyT := rfl

theorem krein_hermitian (x y : KreinVec) : krein y x = krein x y := by
  change join_i (mul16 y.c0 x.c0) (liftNegation (mul16 y.c1 x.c1)) =
    join_i (mul16 x.c0 y.c0) (liftNegation (mul16 x.c1 y.c1))
  rw [mul16_comm y.c0 x.c0, mul16_comm y.c1 x.c1]

theorem krein_indefinite :
    (∃ (x : KreinVec), x ≠ kreinZero ∧ krein x x = onlyT) ∧
    (∃ (x : KreinVec), x ≠ kreinZero ∧ krein x x = onlyF) :=
  ⟨⟨e₁, by decide, rfl⟩, ⟨e₂, by decide, rfl⟩⟩

theorem krein_null_paraconsistent :
    e_null ≠ kreinZero ∧ krein e_null e_null = bothTF :=
  ⟨by decide, rfl⟩

theorem matVec_J (x : KreinVec) : matVec J x = ⟨x.c0, liftNegation x.c1⟩ := by
  apply kreinVec_mk_eq
  · change join_i (mul16 onlyT x.c0) (mul16 unmarked x.c1) = x.c0
    rw [onlyT_mul16, unmarked_mul16, join_i_unmarked]
  · change join_i (mul16 unmarked x.c0) (mul16 onlyF x.c1) = liftNegation x.c1
    rw [unmarked_mul16, onlyF_mul16, unmarked_join_i]

theorem J_krein_isometry (x y : KreinVec) :
    krein (matVec J x) (matVec J y) = krein x y := by
  rw [matVec_J, matVec_J]
  change join_i (mul16 x.c0 y.c0) (liftNegation (mul16 (liftNegation x.c1) (liftNegation y.c1))) =
    join_i (mul16 x.c0 y.c0) (liftNegation (mul16 x.c1 y.c1))
  rw [← liftNegation_mul16, mul16_liftNegation, liftNegation_involutive]

theorem J_krein_selfadjoint (x y : KreinVec) :
    krein (matVec J x) y = krein x (matVec J y) := by
  rw [matVec_J, matVec_J]
  change join_i (mul16 x.c0 y.c0) (liftNegation (mul16 (liftNegation x.c1) y.c1)) =
    join_i (mul16 x.c0 y.c0) (liftNegation (mul16 x.c1 (liftNegation y.c1)))
  rw [← liftNegation_mul16, ← mul16_liftNegation]

-- ============================================================================
-- 4. η Spectral Weld Superoperator: η(A) = J * A * J Absorbing Krein Metric
-- ============================================================================

def eta (A : Mat) : Mat := matMul J (matMul A J)

def kreinAdjoint (A : Mat) : Mat := eta (matT A)

theorem eta_eval (A : Mat) :
    eta A = ⟨A.a00, liftNegation A.a01, liftNegation A.a10, A.a11⟩ := by
  change matMul J (matMul A J) = _
  apply mat_mk_eq
  · change join_i (mul16 onlyT (join_i (mul16 A.a00 onlyT) (mul16 A.a01 unmarked)))
      (mul16 unmarked (join_i (mul16 A.a10 onlyT) (mul16 A.a11 unmarked))) = A.a00
    rw [onlyT_mul16, unmarked_mul16, join_i_unmarked, mul16_onlyT, mul16_unmarked, join_i_unmarked]
  · change join_i (mul16 onlyT (join_i (mul16 A.a00 unmarked) (mul16 A.a01 onlyF)))
      (mul16 unmarked (join_i (mul16 A.a10 unmarked) (mul16 A.a11 onlyF))) = liftNegation A.a01
    rw [onlyT_mul16, unmarked_mul16, join_i_unmarked, mul16_unmarked, unmarked_join_i, mul16_onlyF]
  · change join_i (mul16 unmarked (join_i (mul16 A.a00 onlyT) (mul16 A.a01 unmarked)))
      (mul16 onlyF (join_i (mul16 A.a10 onlyT) (mul16 A.a11 unmarked))) = liftNegation A.a10
    rw [unmarked_mul16, unmarked_join_i, onlyF_mul16, mul16_onlyT, mul16_unmarked, join_i_unmarked]
  · change join_i (mul16 unmarked (join_i (mul16 A.a00 unmarked) (mul16 A.a01 onlyF)))
      (mul16 onlyF (join_i (mul16 A.a10 unmarked) (mul16 A.a11 onlyF))) = A.a11
    rw [unmarked_mul16, unmarked_join_i, onlyF_mul16, mul16_unmarked, unmarked_join_i,
        mul16_onlyF, liftNegation_involutive]

theorem kreinAdjoint_eval (A : Mat) :
    kreinAdjoint A = ⟨A.a00, liftNegation A.a10, liftNegation A.a01, A.a11⟩ := by
  change eta (matT A) = _
  rw [eta_eval]
  rfl

theorem eta_involutive (A : Mat) : eta (eta A) = A := by
  rw [eta_eval, eta_eval]
  apply mat_mk_eq
  · rfl
  · exact liftNegation_involutive A.a01
  · exact liftNegation_involutive A.a10
  · rfl

theorem eta_add (A B : Mat) : eta (matAdd A B) = matAdd (eta A) (eta B) := by
  rw [eta_eval, eta_eval, eta_eval]
  apply mat_mk_eq
  · rfl
  · exact liftNegation_join_i A.a01 B.a01
  · exact liftNegation_join_i A.a10 B.a10
  · rfl

theorem eta_mul (A B : Mat) : eta (matMul A B) = matMul (eta A) (eta B) := by
  rw [eta_eval, eta_eval, eta_eval]
  apply mat_mk_eq
  · change join_i (mul16 A.a00 B.a00) (mul16 A.a01 B.a10) =
      join_i (mul16 A.a00 B.a00) (mul16 (liftNegation A.a01) (liftNegation B.a10))
    rw [← liftNegation_mul16, mul16_liftNegation, liftNegation_involutive]
  · change liftNegation (join_i (mul16 A.a00 B.a01) (mul16 A.a01 B.a11)) =
      join_i (mul16 A.a00 (liftNegation B.a01)) (mul16 (liftNegation A.a01) B.a11)
    rw [liftNegation_join_i, ← mul16_liftNegation, liftNegation_mul16]
  · change liftNegation (join_i (mul16 A.a10 B.a00) (mul16 A.a11 B.a10)) =
      join_i (mul16 (liftNegation A.a10) B.a00) (mul16 A.a11 (liftNegation B.a10))
    rw [liftNegation_join_i, liftNegation_mul16, ← mul16_liftNegation]
  · change join_i (mul16 A.a10 B.a01) (mul16 A.a11 B.a11) =
      join_i (mul16 (liftNegation A.a10) (liftNegation B.a01)) (mul16 A.a11 B.a11)
    rw [← liftNegation_mul16, mul16_liftNegation, liftNegation_involutive]

theorem eta_absorbs_J_left (A : Mat) : matMul J A = matMul (eta A) J := by
  change matMul J A = matMul (matMul J (matMul A J)) J
  rw [matMul_assoc J (matMul A J) J, matMul_assoc A J J, J_sq_one, matMul_matOne]

theorem eta_absorbs_J_right (A : Mat) : matMul A J = matMul J (eta A) := by
  change matMul A J = matMul J (matMul J (matMul A J))
  rw [← matMul_assoc J J (matMul A J), J_sq_one, matOne_matMul]

theorem krein_adjoint_eta (A : Mat) (x y : KreinVec) :
    krein (matVec A x) y = krein x (matVec (kreinAdjoint A) y) := by
  rw [kreinAdjoint_eval]
  change join_i (mul16 (join_i (mul16 A.a00 x.c0) (mul16 A.a01 x.c1)) y.c0)
      (liftNegation (mul16 (join_i (mul16 A.a10 x.c0) (mul16 A.a11 x.c1)) y.c1)) =
    join_i (mul16 x.c0 (join_i (mul16 A.a00 y.c0) (mul16 (liftNegation A.a10) y.c1)))
      (liftNegation (mul16 x.c1 (join_i (mul16 (liftNegation A.a01) y.c0) (mul16 A.a11 y.c1))))
  rw [mul16_join_i_right, mul16_join_i_right, liftNegation_join_i]
  rw [mul16_join_i_left, mul16_join_i_left, liftNegation_join_i]
  have h1 : mul16 (mul16 A.a00 x.c0) y.c0 = mul16 x.c0 (mul16 A.a00 y.c0) := by
    rw [mul16_comm A.a00 x.c0, mul16_assoc]
  have h2 : mul16 (mul16 A.a01 x.c1) y.c0 =
      liftNegation (mul16 x.c1 (mul16 (liftNegation A.a01) y.c0)) := by
    rw [mul16_comm A.a01 x.c1, mul16_assoc]
    rw [← liftNegation_mul16 A.a01 y.c0, mul16_liftNegation x.c1 (mul16 A.a01 y.c0),
        liftNegation_involutive]
  have h3 : liftNegation (mul16 (mul16 A.a10 x.c0) y.c1) =
      mul16 x.c0 (mul16 (liftNegation A.a10) y.c1) := by
    rw [mul16_comm A.a10 x.c0, mul16_assoc, ← mul16_liftNegation, liftNegation_mul16]
  have h4 : liftNegation (mul16 (mul16 A.a11 x.c1) y.c1) =
      liftNegation (mul16 x.c1 (mul16 A.a11 y.c1)) := by
    rw [mul16_comm A.a11 x.c1, mul16_assoc]
  rw [h1, h2, h3, h4]
  exact join_i_swap4 _ _ _ _

-- ============================================================================
-- 5. Defective Jordan Block N, Projector P, Bridge Commutator [P, N] = N ≠ 0
-- ============================================================================

def P : Mat := ⟨onlyT, unmarked, unmarked, unmarked⟩
def Q : Mat := ⟨unmarked, unmarked, unmarked, onlyT⟩
def N : Mat := ⟨unmarked, onlyT, unmarked, unmarked⟩

def comm (A B : Mat) : Mat := matSub (matMul A B) (matMul B A)

theorem P_idempotent : matMul P P = P := rfl
theorem Q_idempotent : matMul Q Q = Q := rfl
theorem P_Q_orthogonal : matMul P Q = matZero ∧ matMul Q P = matZero := ⟨rfl, rfl⟩
theorem P_add_Q : matAdd P Q = matOne := rfl

theorem N_nilpotent : matMul N N = matZero := rfl
theorem N_nonzero : N ≠ matZero := by decide

theorem bridge_commutator : comm P N = N ∧ N ≠ matZero :=
  ⟨rfl, by decide⟩

-- Non-Hermitian Krein-self-adjoint PT witness: matT H_PT ≠ H_PT, kreinAdjoint H_PT = H_PT
def H_PT : Mat := ⟨onlyT, onlyT, onlyF, onlyT⟩

theorem H_PT_nonHermitian_yet_KreinSelfAdjoint :
    matT H_PT ≠ H_PT ∧ kreinAdjoint H_PT = H_PT :=
  ⟨by decide, rfl⟩

-- ============================================================================
-- 6. Parity Split FP / EP (Sector Gates and Operator Parity Decomposition)
-- ============================================================================

-- State-level sector projections (⊤ EVALT / FP vs ⊥ EVALF / EP vs Moat)
def evalT (x : Sixteen3) : Sixteen3 := meet_i x (ofBelnap false true false true)
def evalF (x : Sixteen3) : Sixteen3 := meet_i x (ofBelnap false false true true)
def evalMoat (x : Sixteen3) : Sixteen3 := meet_i x (ofBelnap true false false true)

-- Operator-level FP (η-even) and EP (η-odd) decomposition
def fpPart (A : Mat) : Mat :=
  matAdd (matMul P (matMul A P)) (matMul Q (matMul A Q))

def epPart (A : Mat) : Mat :=
  matAdd (matMul P (matMul A Q)) (matMul Q (matMul A P))

private theorem matMul_P_left (A : Mat) :
    matMul P A = ⟨A.a00, A.a01, unmarked, unmarked⟩ := by
  apply mat_mk_eq
  · change join_i (mul16 onlyT A.a00) (mul16 unmarked A.a10) = A.a00
    rw [onlyT_mul16, unmarked_mul16, join_i_unmarked]
  · change join_i (mul16 onlyT A.a01) (mul16 unmarked A.a11) = A.a01
    rw [onlyT_mul16, unmarked_mul16, join_i_unmarked]
  · change join_i (mul16 unmarked A.a00) (mul16 unmarked A.a10) = unmarked
    rw [unmarked_mul16, unmarked_mul16, join_i_unmarked]
  · change join_i (mul16 unmarked A.a01) (mul16 unmarked A.a11) = unmarked
    rw [unmarked_mul16, unmarked_mul16, join_i_unmarked]

private theorem matMul_P_right (A : Mat) :
    matMul A P = ⟨A.a00, unmarked, A.a10, unmarked⟩ := by
  apply mat_mk_eq
  · change join_i (mul16 A.a00 onlyT) (mul16 A.a01 unmarked) = A.a00
    rw [mul16_onlyT, mul16_unmarked, join_i_unmarked]
  · change join_i (mul16 A.a00 unmarked) (mul16 A.a01 unmarked) = unmarked
    rw [mul16_unmarked, mul16_unmarked, join_i_unmarked]
  · change join_i (mul16 A.a10 onlyT) (mul16 A.a11 unmarked) = A.a10
    rw [mul16_onlyT, mul16_unmarked, join_i_unmarked]
  · change join_i (mul16 A.a10 unmarked) (mul16 A.a11 unmarked) = unmarked
    rw [mul16_unmarked, mul16_unmarked, join_i_unmarked]

private theorem matMul_Q_left (A : Mat) :
    matMul Q A = ⟨unmarked, unmarked, A.a10, A.a11⟩ := by
  apply mat_mk_eq
  · change join_i (mul16 unmarked A.a00) (mul16 unmarked A.a10) = unmarked
    rw [unmarked_mul16, unmarked_mul16, join_i_unmarked]
  · change join_i (mul16 unmarked A.a01) (mul16 unmarked A.a11) = unmarked
    rw [unmarked_mul16, unmarked_mul16, join_i_unmarked]
  · change join_i (mul16 unmarked A.a00) (mul16 onlyT A.a10) = A.a10
    rw [unmarked_mul16, onlyT_mul16, unmarked_join_i]
  · change join_i (mul16 unmarked A.a01) (mul16 onlyT A.a11) = A.a11
    rw [unmarked_mul16, onlyT_mul16, unmarked_join_i]

private theorem matMul_Q_right (A : Mat) :
    matMul A Q = ⟨unmarked, A.a01, unmarked, A.a11⟩ := by
  apply mat_mk_eq
  · change join_i (mul16 A.a00 unmarked) (mul16 A.a01 unmarked) = unmarked
    rw [mul16_unmarked, mul16_unmarked, join_i_unmarked]
  · change join_i (mul16 A.a00 unmarked) (mul16 A.a01 onlyT) = A.a01
    rw [mul16_unmarked, mul16_onlyT, unmarked_join_i]
  · change join_i (mul16 A.a10 unmarked) (mul16 A.a11 unmarked) = unmarked
    rw [mul16_unmarked, mul16_unmarked, join_i_unmarked]
  · change join_i (mul16 A.a10 unmarked) (mul16 A.a11 onlyT) = A.a11
    rw [mul16_unmarked, mul16_onlyT, unmarked_join_i]

theorem fpPart_eval (A : Mat) : fpPart A = ⟨A.a00, unmarked, unmarked, A.a11⟩ := by
  change matAdd (matMul P (matMul A P)) (matMul Q (matMul A Q)) = _
  rw [matMul_P_right, matMul_P_left, matMul_Q_right, matMul_Q_left]
  apply mat_mk_eq
  · change join_i A.a00 unmarked = A.a00; rw [join_i_unmarked]
  · rfl
  · rfl
  · change join_i unmarked A.a11 = A.a11; rw [unmarked_join_i]

theorem epPart_eval (A : Mat) : epPart A = ⟨unmarked, A.a01, A.a10, unmarked⟩ := by
  change matAdd (matMul P (matMul A Q)) (matMul Q (matMul A P)) = _
  rw [matMul_Q_right, matMul_P_left, matMul_P_right, matMul_Q_left]
  apply mat_mk_eq
  · rfl
  · change join_i A.a01 unmarked = A.a01; rw [join_i_unmarked]
  · change join_i unmarked A.a10 = A.a10; rw [unmarked_join_i]
  · rfl

theorem parity_split (A : Mat) : matAdd (fpPart A) (epPart A) = A := by
  rw [fpPart_eval, epPart_eval]
  apply mat_mk_eq
  · change join_i A.a00 unmarked = A.a00; rw [join_i_unmarked]
  · change join_i unmarked A.a01 = A.a01; rw [unmarked_join_i]
  · change join_i unmarked A.a10 = A.a10; rw [unmarked_join_i]
  · change join_i A.a11 unmarked = A.a11; rw [join_i_unmarked]

theorem eta_fp_even (A : Mat) : eta (fpPart A) = fpPart A := by
  rw [fpPart_eval, eta_eval]
  rfl

theorem eta_ep_odd (A : Mat) : eta (epPart A) = matNeg (epPart A) := by
  rw [epPart_eval, eta_eval]
  rfl

theorem eta_via_parity_split (A : Mat) :
    eta A = matAdd (fpPart A) (matNeg (epPart A)) := by
  rw [eta_eval, fpPart_eval, epPart_eval]
  apply mat_mk_eq
  · change A.a00 = join_i A.a00 unmarked; rw [join_i_unmarked]
  · change liftNegation A.a01 = join_i unmarked (liftNegation A.a01); rw [unmarked_join_i]
  · change liftNegation A.a10 = join_i unmarked (liftNegation A.a10); rw [unmarked_join_i]
  · change A.a11 = join_i A.a11 unmarked; rw [join_i_unmarked]

theorem P_is_pure_FP : fpPart P = P ∧ epPart P = matZero := ⟨rfl, rfl⟩
theorem N_is_pure_EP : fpPart N = matZero ∧ epPart N = N := ⟨rfl, rfl⟩

-- ============================================================================
-- 7. Frobenius μ ∘ δ = id, Re-entry Inc, Paradox Oscillation, & Winding
-- ============================================================================

-- ∈ FSPLIT (δ) and ∋ FFUSE (μ)
def delta (s : Sixteen3) : Sixteen3 × Sixteen3 :=
  (⟨s.hasN, s.hasT, false, false⟩, ⟨false, false, s.hasF, s.hasB⟩)

def mu (p : Sixteen3 × Sixteen3) : Sixteen3 :=
  join_i p.1 p.2

theorem mu_delta (s : Sixteen3) : mu (delta s) = s := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem delta_mu_not_id : delta (mu (onlyF, onlyT)) ≠ (onlyF, onlyT) := by decide

-- 3-arm Grammar Frobenius ({T}, {F}, {N, B})
def delta3 (s : Sixteen3) : Sixteen3 × Sixteen3 × Sixteen3 :=
  (⟨false, s.hasT, false, false⟩, ⟨false, false, s.hasF, false⟩, ⟨s.hasN, false, false, s.hasB⟩)

def mu3 (t : Sixteen3 × Sixteen3 × Sixteen3) : Sixteen3 :=
  join_i t.1 (join_i t.2.1 t.2.2)

theorem mu3_delta3 (s : Sixteen3) : mu3 (delta3 s) = s := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

-- Krein-register Frobenius splitting designated truth (FP) from non-truth (EP/Gap)
def deltaK (s : Sixteen3) : KreinVec :=
  ⟨⟨false, s.hasT, false, s.hasB⟩, ⟨s.hasN, false, s.hasF, false⟩⟩

def muK (v : KreinVec) : Sixteen3 :=
  join_i v.c0 v.c1

theorem muK_deltaK (s : Sixteen3) : muK (deltaK s) = s := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

-- ⊙ IMSCRIB: non-commutative re-entry operator Inc
def inc (x y : Sixteen3) : Sixteen3 :=
  if x == y then x else join_i x (evalT y)

theorem inc_non_void : inc onlyT onlyT ≠ unmarked := by decide
theorem inc_noncommutative : inc onlyT onlyF ≠ inc onlyF onlyT := by decide
theorem inc_complete_fixed : inc complete complete = complete := rfl

theorem inc_diag_idempotent (x : Sixteen3) : inc (inc x x) (inc x x) = inc x x := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

-- ⊞ ENGAGR: paradox-tolerant non-halting oscillation
def stepOsc (s : Sixteen3) : Sixteen3 :=
  if s == bothTF then onlyB
  else if s == onlyB then bothTF
  else heldClosure s

theorem stepOsc_paradox_nonhalting :
    stepOsc bothTF = onlyB ∧ stepOsc onlyB = bothTF ∧
    stepOsc (stepOsc bothTF) = bothTF ∧ stepOsc bothTF ≠ unmarked :=
  ⟨rfl, rfl, rfl, by decide⟩

-- ⊡ IFIX: informational walk / winding to totality
def wind (s : Sixteen3) : Sixteen3 :=
  if !s.hasN then ⟨true, s.hasT, s.hasF, s.hasB⟩
  else if !s.hasT then ⟨s.hasN, true, s.hasF, s.hasB⟩
  else if !s.hasF then ⟨s.hasN, s.hasT, true, s.hasB⟩
  else ⟨s.hasN, s.hasT, s.hasF, true⟩

def work (s : Sixteen3) : Nat :=
  (if s.hasN then 0 else 1) +
  (if s.hasT then 0 else 1) +
  (if s.hasF then 0 else 1) +
  (if s.hasB then 0 else 1)

def stage : Nat → Sixteen3
  | 0 => unmarked
  | 1 => onlyN
  | 2 => ofBelnap true true false false
  | 3 => ofBelnap true true true false
  | _ => complete

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem wind_stage_three : wind (stage 3) = stage 4 := rfl
theorem three_steps_fall_short : iter wind 3 unmarked ≠ complete := by decide

theorem wind_four_from_any (s : Sixteen3) : iter wind 4 s = complete := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem wind_extensive (s : Sixteen3) : le_i s (wind s) = true := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide

theorem wind_monotone (s t : Sixteen3) :
    le_i s t = true → le_i (wind s) (wind t) = true := by
  rcases s with ⟨sn, st, sf, sb⟩
  rcases t with ⟨tn, tt, tf, tb⟩
  cases sn <;> cases st <;> cases sf <;> cases sb <;>
    cases tn <;> cases tt <;> cases tf <;> cases tb <;> decide

theorem work_le_four (s : Sixteen3) : work s ≤ 4 := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide

theorem work_wind_step (s : Sixteen3) (h : s ≠ complete) :
    work (wind s) + 1 = work s := by
  revert h
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide

-- ============================================================================
-- 8. All 12 CLINK Axes ⊢ .. ⊡ Realized on CL8NK/FP and CL9NK/EP
-- ============================================================================

structure Clink12 where
  vinit_seed   : Sixteen3                       -- ⊢ Dimensionality
  tanch_sym    : Mat                            -- ⊣ Topology
  afwd_op      : Mat                            -- ≻ Coupling
  arev_op      : Sixteen3 → Sixteen3            -- ≺ Parity
  clink_pair   : Mat × Mat                      -- ⋈ Fidelity
  evalT_gate   : Sixteen3 → Sixteen3            -- ⊤ Kinetics
  fsplit_delta : Sixteen3 → Sixteen3 × Sixteen3 -- ∈ Cardinality (δ)
  ffuse_mu     : Sixteen3 × Sixteen3 → Sixteen3 -- ∋ Composition (μ)
  imscrib_inc  : Sixteen3 → Sixteen3 → Sixteen3 -- ⊙ Criticality (Inc)
  evalF_gate   : Sixteen3 → Sixteen3            -- ⊥ Chirality
  engagr_osc   : Sixteen3 → Sixteen3            -- ⊞ Stoichiometry
  ifix_wind    : Sixteen3 → Sixteen3            -- ⊡ Winding

def ClinkWeldSound (c : Clink12) : Prop :=
  (matMul c.tanch_sym c.tanch_sym = matOne ∧ matT c.tanch_sym = c.tanch_sym) ∧
  (∀ x : Sixteen3, c.arev_op (c.arev_op x) = x) ∧
  (∀ s : Sixteen3, c.ffuse_mu (c.fsplit_delta s) = s) ∧
  (∀ s : Sixteen3, iter c.ifix_wind 4 s = complete) ∧
  (c.imscrib_inc complete complete = complete ∧
    c.imscrib_inc onlyT onlyF ≠ c.imscrib_inc onlyF onlyT) ∧
  (c.engagr_osc bothTF ≠ unmarked ∧ c.engagr_osc (c.engagr_osc bothTF) = bothTF)

def clinkFP : Clink12 where
  vinit_seed   := onlyT
  tanch_sym    := J
  afwd_op      := P
  arev_op      := liftNegation
  clink_pair   := (P, P)
  evalT_gate   := evalT
  fsplit_delta := delta
  ffuse_mu     := mu
  imscrib_inc  := inc
  evalF_gate   := evalF
  engagr_osc   := stepOsc
  ifix_wind    := wind

def clinkEP : Clink12 where
  vinit_seed   := bothTF
  tanch_sym    := J
  afwd_op      := N
  arev_op      := liftNegation
  clink_pair   := (P, N)
  evalT_gate   := evalT
  fsplit_delta := delta
  ffuse_mu     := mu
  imscrib_inc  := inc
  evalF_gate   := evalF
  engagr_osc   := stepOsc
  ifix_wind    := wind

theorem clinkFP_sound : ClinkWeldSound clinkFP :=
  ⟨ ⟨J_sq_one, J_selfadjoint⟩,
    liftNegation_involutive,
    mu_delta,
    wind_four_from_any,
    ⟨inc_complete_fixed, inc_noncommutative⟩,
    ⟨stepOsc_paradox_nonhalting.2.2.2, stepOsc_paradox_nonhalting.2.2.1⟩ ⟩

theorem clinkFP_sector_laws :
    fpPart clinkFP.afwd_op = clinkFP.afwd_op ∧
    eta clinkFP.afwd_op = clinkFP.afwd_op ∧
    matMul clinkFP.afwd_op clinkFP.afwd_op = clinkFP.afwd_op ∧
    matMul clinkFP.clink_pair.1 clinkFP.clink_pair.2 =
      matMul clinkFP.clink_pair.2 clinkFP.clink_pair.1 ∧
    comm clinkFP.clink_pair.1 clinkFP.clink_pair.2 =
      ⟨bothTF, unmarked, unmarked, unmarked⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem clinkEP_sound : ClinkWeldSound clinkEP :=
  ⟨ ⟨J_sq_one, J_selfadjoint⟩,
    liftNegation_involutive,
    mu_delta,
    wind_four_from_any,
    ⟨inc_complete_fixed, inc_noncommutative⟩,
    ⟨stepOsc_paradox_nonhalting.2.2.2, stepOsc_paradox_nonhalting.2.2.1⟩ ⟩

theorem clinkEP_sector_laws :
    epPart clinkEP.afwd_op = clinkEP.afwd_op ∧
    eta clinkEP.afwd_op = matNeg clinkEP.afwd_op ∧
    matMul clinkEP.afwd_op clinkEP.afwd_op = matZero ∧
    matMul clinkEP.clink_pair.1 clinkEP.clink_pair.2 ≠
      matMul clinkEP.clink_pair.2 clinkEP.clink_pair.1 ∧
    comm clinkEP.clink_pair.1 clinkEP.clink_pair.2 = N ∧
    N ≠ matZero :=
  ⟨rfl, rfl, rfl, by decide, rfl, N_nonzero⟩

-- ============================================================================
-- 9. Axiom Hygiene Audit & Executable 16-Mask Sanity Check
-- ============================================================================

#print axioms order_independence
#print axioms mul16_assoc
#print axioms J_selfadjoint
#print axioms J_sq_one
#print axioms krein_hermitian
#print axioms krein_indefinite
#print axioms eta_involutive
#print axioms eta_mul
#print axioms eta_absorbs_J_left
#print axioms krein_adjoint_eta
#print axioms bridge_commutator
#print axioms parity_split
#print axioms eta_via_parity_split
#print axioms mu_delta
#print axioms delta_mu_not_id
#print axioms inc_diag_idempotent
#print axioms stepOsc_paradox_nonhalting
#print axioms wind_four_from_any
#print axioms work_wind_step
#print axioms clinkFP_sound
#print axioms clinkFP_sector_laws
#print axioms clinkEP_sound
#print axioms clinkEP_sector_laws

#eval
  let ok := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].all fun m =>
    iter wind 4 (ofMask m) == complete
  if ok then "EtaSpectralWeld (Sixteen3): all 16 states wind to complete."
  else "ERROR"

end Imscribing.EtaSpectralWeld