
open import Function
  using
    ( Inverseˡ
    ; Inverseʳ
    ; Inverseᵇ
    ; _∘_
    ; _∘₂_
    ; StrictlyInverseˡ
    ; StrictlyInverseʳ
    ; id
    ; _$_
    ; _∋_
    )
open import Data.Product using (Σ; ∃; _×_; _,_; proj₁; proj₂; map-Σ; swap; uncurry) renaming (map₂ to map₂P)
open import Data.Product.Properties using (,-injective; Σ-≡,≡→≡)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; subst; trans; refl; erefl; cong)
open import Data.Nat hiding (_≟_; _⊔_)
open import Data.Fin
open import Data.Fin.Permutation using (Permutation′) renaming (insert to insert´; id to idPerm´; transpose to transpose´; remove to remove´)
open import Data.Fin.Properties
open import Data.List using (foldr; downFrom) renaming (map to mapL)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤; tt)
import Data.Sum.Base
open import Relation.Nullary using (yes; no)
open import Data.List.Fresh using ()
open import Data.Nat.Properties using (n<1+n)
import Data.Vec as Vec

module Enumeration where

module VecFresh where
  open import Level using (Level; _⊔_)
  open import Data.Bool.Base using (true; false; if_then_else_)
  open import Data.Unit.Polymorphic.Base renaming (⊤ to ⊤P)
  open import Data.Product.Base using (∃; _×_; _,_; -,_; proj₁; proj₂)
  open import Data.List.Relation.Unary.All using (All; []; _∷_)
  open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
  open import Data.Maybe.Base as Maybe using (Maybe; just; nothing)
  open import Data.Nat.Base using (ℕ; zero; suc)
  open import Function.Base using (_∘′_; flip; id; _on_)
  open import Relation.Nullary using (does)
  open import Relation.Unary as U using (Pred)
  open import Relation.Binary.Core using (Rel)
  import Relation.Binary.Definitions as B using (Reflexive)
  open import Relation.Nary using (_⇒_; ∀[_])

  module _ {a} (A : Set a) {r} (R : Rel A r) where

    data Vec# : ℕ → Set (a ⊔ r)
    fresh : {n : ℕ} → (a : A) (as : Vec# n) → Set r

    data Vec# where
      []   : Vec# zero
      cons : {n : ℕ} (a : A) (as : Vec# n) → fresh a as → Vec# (suc n)

    -- Whenever R can be reconstructed by η-expansion (e.g. because it is
    -- the erasure ⌊_⌋ of a decidable predicate, cf. Relation.Nary) or we
    -- do not care about the proof, it is convenient to get back vec syntax.

    infixr 5 _∷#_
    pattern _∷#_ x xs = cons x xs _

    fresh a []        = ⊤P
    fresh a (x ∷# xs) = R a x × fresh a xs

    castLen : ∀ {x y} → x ≡ y → Vec# x → Vec# y
    castLen refl x₁ = x₁

  -- Convenient notation for freshness making A and R implicit parameters
  infix 5 _#_
  _#_ : ∀ {aa} {A : Set aa} {r} {R : Rel A r} {n : ℕ} (a : A) (as : Vec# A R n) → Set r
  _#_ = fresh _ _

  module _ {a} {b} {A : Set a} {r} {R : Rel A r} {B : Set b} {s} {S : Rel B s} (f : A → B) (R⇒S : ∀[ R ⇒ (S on f) ]) where

    map   : {n : ℕ} → Vec# A R n → Vec# B S n
    map-# : ∀ {n : ℕ} {a} as → _#_ {n = n} a as → f a # map {n = n} as

    map []             = []
    map (cons a as ps) = cons (f a) (map as) (map-# as ps)

    map-# []        _        = _
    map-# (a ∷# as) (p , ps) = R⇒S p , map-# as ps

  module _ {a} {b} {A : Set a} {n : ℕ} {B : Set b} {r} {R : Rel B r} (f : A → B) where

    map₁ : Vec# A (R on f) n → Vec# B R n
    map₁ = map f id

  module _ {a} {A : Set a} {n : ℕ} {r} {R : Rel A r} {s} {S : Rel A s} (R⇒S : ∀[ R ⇒ S ]) where

    map₂ : Vec# A R n → Vec# A S n
    map₂ = map id R⇒S

  length : ∀ {a} {A : Set a} {n : ℕ} → ∀ {r} → {R : Rel A r} → Vec# A R n → ℕ
  length []        = 0
  length (_ ∷# xs) = suc (length xs)

  import Data.List.Fresh as F
  open F using (List#)

  module _ {a : Level} {A : Set a} {r} {R : Rel A r} where
    toFreshList : {n : ℕ} → Vec# A R n → List# A R
    toFreshList-# : ∀ {n : ℕ} {a} as → a # as → a F.# toFreshList {n = n} as

    toFreshList [] = List#.[]
    toFreshList (cons a x x₁) = List#.cons a (toFreshList x) (toFreshList-# x x₁)

    toFreshList-# {zero} [] _ = _
    toFreshList-# {_} (cons x xs x₁) (p , ps) = p , toFreshList-# xs ps

    fromFreshList : (l : List# A R) → Vec# A R (F.length l)
    fromFreshList-# : ∀ {n : ℕ} {a} {as : List# A R} → F._#_ a as → a # fromFreshList as

    fromFreshList List#.[] = []
    fromFreshList (List#.cons a x x₁) = cons a (fromFreshList x) (fromFreshList-# {F.length x} x₁)

    fromFreshList-# {g} {a} {List#.[]} _ = _
    fromFreshList-# {g} {a} {List#.cons a₁ b x₁} (fst , snd) = fst , fromFreshList-# {length (fromFreshList b)} snd

    simplify-length : {n : ℕ} → (m : ℕ) → (as : Vec# A R n) → F.length (F.take m (toFreshList as)) ≡ m ⊓ n
    simplify-length zero as = refl
    simplify-length (suc m) [] = refl
    simplify-length (suc m) (cons a as x) = cong suc (simplify-length m as)

    take   : {n : ℕ} → (m : ℕ) → (as : Vec# A R n) → Vec# A R (m ⊓ n)
    take-# : {n : ℕ} → ∀ m a (as : Vec# A R n) → a # as → a # take (m ⊓ n) as

    take m x rewrite sym (simplify-length m x) = fromFreshList (F.take m (toFreshList x))

    take-# {n} m aa as e
      rewrite sym (simplify-length {n} m as)
      rewrite sym (simplify-length {n} (F.length (F.take m (toFreshList as))) as)
      = fromFreshList-# {n = n} (F.take-# (F.length (F.take m (toFreshList as))) aa (toFreshList as) (toFreshList-# as e))

    drop : {n : ℕ} (m : ℕ) → Vec# A R n → Vec# A R (n ∸ m)
    drop zero    as        = as
    drop (suc n) []        = []
    drop (suc n) (a ∷# as) = drop n as

  ------------------------------------------------------------------------
  -- Relationship to Vec and AllPairs

  toVec : ∀ {a r n} {A : Set a} {R : Rel A r} → Vec# A R n → ∃ (AllPairs R)
  toAll : ∀ {a r n} {A : Set a} {R : Rel A r} {x} xs → fresh A R {n} x xs → All (R x) (proj₁ (toVec xs))

  toVec {n = zero} []         = -, []
  toVec {n = n}(cons x xs ps) = -, toAll xs ps ∷ proj₂ (toVec xs)

  toAll []        ps       = []
  toAll (a ∷# as) (p , ps) = p ∷ toAll as ps

  open Vec using ([]; _∷_)

  fromVec   : ∀ {a r} {A : Set a} {n} {R : Rel A r}     {xs : Vec.Vec A n} → AllPairs R (Vec.toList xs) → Vec# A R n
  fromVec-# : ∀ {a r} {A : Set a} {n} {R : Rel A r} {x} {xs : Vec.Vec A n} (ps : AllPairs R (Vec.toList xs)) → All (R x) (Vec.toList xs) → _#_ {A = A} {n = n} x (fromVec ps)

  fromVec {n = zero} {xs = []} [] = []
  fromVec {n = suc n} {xs = x ∷ xs} (r ∷ rs) = cons x (fromVec rs) (fromVec-# rs r)

  fromVec-# {n = zero} {xs = []} [] _ = _
  fromVec-# {n = suc n} {xs = x₁ ∷ xs} (p ∷ ps) (r ∷ rs) = r , fromVec-# ps rs

Permutation = foldr _×_ ⊤ ∘ mapL (Fin ∘ suc) ∘ downFrom

Fin!ToPerm : ∀ n → Fin (n !) → Permutation n
Fin!ToPerm zero zero = tt
Fin!ToPerm (suc n) x = map₂P (Fin!ToPerm n) (remQuot {m = suc n} (n !) x)

PermToFin! : ∀ n → Permutation n → Fin (n !)
PermToFin! zero tt = zero
PermToFin! (suc n) (fst , snd) = combine fst (PermToFin! n snd)

FinPermInv : ∀ n → Inverseᵇ _≡_ _≡_ (Fin!ToPerm n) (PermToFin! n)
FinPermInv zero .proj₁ x = refl
FinPermInv (suc n) .proj₁ {fst , snd} {y₁} refl = trans
  (cong (map₂P (Fin!ToPerm n)) (remQuot-combine fst (PermToFin! n snd)))
  (cong (fst ,_) (FinPermInv n .proj₁ {snd} {PermToFin! n snd} refl))
FinPermInv zero .proj₂ {zero} refl = refl
FinPermInv (suc n) .proj₂ {j} refl = trans
  (cong (combine (remQuot (n !) j .proj₁)) (FinPermInv n .proj₂ refl))
  (combine-remQuot (n !) j)

permToFn : ∀ n → Permutation n → Permutation′ n
permToFn (zero) tt = idPerm´
permToFn (suc n) (fst , snd) = insert´ (fromℕ n) fst (permToFn n snd)

fnToPerm : ∀ n → Permutation′ n → Permutation n
fnToPerm zero p = tt
fnToPerm (suc n) f@record { to = to ; from = from ; to-cong = to-cong ; from-cong = from-cong ; inverse = inverse }
  = to (fromℕ n) , fnToPerm n (remove´ (fromℕ n) f)

--PermToFnInv : ∀ n → StrictlyInverseʳ _≡_ (permToFn n) (fnToPerm n)
--PermToFnInv zero tt = refl
--PermToFnInv (suc n) (i , snd) = Σ-≡,≡→≡ ({!   !} , {!   !}) --Σ-≡,≡→≡ ({!  !} , {!   !})

-- I don't think apply is useful yet, since I'm trying to define
-- composition and doing it with functions instead of permutations feels wrong
module apply where
  open import Function.Bundles using (Inverse)
  open Inverse using (to; from; inverse)

  Apply : ∀ {n} → Permutation n → Fin n → Fin n
  Apply {n} p f = permToFn n p .to f

  UnApply : ∀ {n} → Permutation n → Fin n → Fin n
  UnApply {n} p f = permToFn n p .from f

  applyInverse : ∀ {n} → (p : Permutation n) → Inverseᵇ _≡_ _≡_ (Apply p) (UnApply p)
  applyInverse {n} p = permToFn n p .inverse

idPerm : ∀ {n} → Permutation n
idPerm {zero} = tt
idPerm {suc n} = fromℕ n , idPerm {n}

open import Data.Bool using (true; false; if_then_else_)
open import Data.Bool.Properties using (if-cong; if-eta)

X≢ᵇsucX : ∀ n → (n ≡ᵇ suc n) ≡ false
X≢ᵇsucX zero = refl
X≢ᵇsucX (suc n) = X≢ᵇsucX n

X≡ᵇY→X≡Y : ∀ n m → (n ≡ᵇ m) ≡ true → n ≡ m
X≡ᵇY→X≡Y zero zero refl = refl
X≡ᵇY→X≡Y (suc n) (suc m) x = cong suc (X≡ᵇY→X≡Y n m x)


X<ᵇsucX : ∀ n → (n <ᵇ suc n) ≡ true
X<ᵇsucX zero = refl
X<ᵇsucX (suc n) = X<ᵇsucX n

lower₁FromTopNoProof : ∀ {n} → Fin (suc (suc n)) → Fin (suc (suc n)) → Fin (suc n)
lower₁FromTopNoProof {zero} rem zero = zero
lower₁FromTopNoProof {zero} rem (suc zero) = zero
lower₁FromTopNoProof {suc n} zero zero = suc zero
lower₁FromTopNoProof {suc n} (suc rem) zero = zero
lower₁FromTopNoProof {suc n} zero (suc i) = i
lower₁FromTopNoProof {suc n} (suc removed) (suc i) = inject₁ (lower₁FromTopNoProof {n} removed i) -- suc (lower₁FromTopNoProof {n} removed i)

fnToPerm2 : ∀ {n} → (f : Fin n → Fin n) → Permutation n
fnToPerm2 {zero} f = tt
fnToPerm2 {suc zero} f = zero , tt
fnToPerm2 {2+ n} f = f (fromℕ (suc n)) , fnToPerm2 (lower₁FromTopNoProof (f (fromℕ (suc n))) ∘ f ∘ inject₁)

rot1Perm : ∀ {n} → Permutation n → Permutation n
rot1Perm {zero} tt = tt
rot1Perm {suc zero} (zero , tt) = zero , tt
rot1Perm {2+ n} (zero , snd) = fromℕ (suc n) , snd
rot1Perm {2+ n} (suc fst , snd) = inject₁ fst , rot1Perm snd

_ = (rot1Perm (# 0 , # 0 , # 0 , tt)) ≡ (# 2 , # 0 , # 0 , tt) ∋ refl
_ = (rot1Perm (# 2 , # 1 , # 0 , tt)) ≡ (suc (zero {1}) , # 0 , # 0 , tt) ∋ refl

-- TODO Transpose List
open import Data.List using ([]) renaming (_∷_ to _∷L_; map to mapL)
open import Data.Product using () renaming (map to mapP)
open import Data.Fin.Permutation.Transposition.List using (TranspositionList)
toTranspositionList : ∀ n → Permutation n → TranspositionList n
toTranspositionList zero tt = []
toTranspositionList (suc n) (fst , snd) = (zero , fst) ∷L mapL (mapP suc suc) (toTranspositionList n snd)

--fromTranspositionList : ∀ n → TranspositionList n → Permutation n
--fromTranspositionList n [] = idPerm {n}
--fromTranspositionList (suc n) (x ∷L x₁) = {!   !} , {!   !}

_ = Fin!ToPerm 3 (# 0) ≡ (# 0 , # 0 , # 0 , tt) ∋ refl -- 2, 1, 0
_ = Fin!ToPerm 3 (# 1) ≡ (# 0 , # 1 , # 0 , tt) ∋ refl -- 2, 0, 1
_ = Fin!ToPerm 3 (# 2) ≡ (# 1 , # 0 , # 0 , tt) ∋ refl -- 1, 2, 0
_ = Fin!ToPerm 3 (# 3) ≡ (# 1 , # 1 , # 0 , tt) ∋ refl -- 0, 2, 1
_ = Fin!ToPerm 3 (# 4) ≡ (# 2 , # 0 , # 0 , tt) ∋ refl -- 1, 0, 2
_ = Fin!ToPerm 3 (# 5) ≡ (# 2 , # 1 , # 0 , tt) ∋ refl -- 0, 1, 2

module PermutationAsUniqueVec where
  open import Relation.Nary using (⌊_⌋)
  open import Relation.Nullary.Decidable using (¬?)
  open VecFresh
  
  PermutationVecDec : ℕ → Set
  PermutationVecDec n = Vec# (Fin n) ⌊ ¬? ∘₂ _≟_ ⌋ n
  PermutationVec : ℕ → Set
  PermutationVec n = Vec# (Fin n) (λ x y → x ≡ y → ⊥) n
  -- (≍↕0){∾˝(0∾˘1+𝕩)⊸⊏˘⍒˘=⌜˜↕𝕨}´-⟜↕j0

  open import Relation.Nary using (liftₙ)
  open import Level renaming (suc to sucL; zero to zeroL)

  --permToPermutationVec : ∀ {n} → Permutation n → PermutationVec n
  --permToPermutationVec {suc n} (x , xs) = cons zero (map suc {!   !} (permToPermutationVec xs)) {!  !}

--  Fin!ToPermVec : ∀ {n} → Fin (n !) → PermutationVec n
--  Fin!ToPermVec {0} zero       = []
--  Fin!ToPermVec {suc n} x = AppendToPermutation (Fin!ToPermVec {n} (remQuot {suc n} (n !) x .proj₂)) (remQuot {suc n} (n !) x .proj₁)

--  insertIntoPermutationVec : ∀ {n} → PermutationVec n → Fin n → PermutationVec (suc n)
--  insertIntoPermutationVec {suc n} (cons a x y) zero = cons (inject₁ a) (cons (fromℕ (suc n)) (map inject₁ {!   !} x) {!   !}) {!   !}
--    where
--    f : Relation.Nary.∀[_] {{!   !}} {{!   !}} {{!   !}} {{!   !}} {! (⌊ ¬? ∘₂ _≟_ ⌋ Relation.Nary.⇒
--        (⌊ ¬? ∘₂ _≟_ ⌋ Function.on inject₁))  !}
--    f = {!   !}


--  permToUniqueVec : ∀ {n} → Permutation n → PermutationVec n
--  permToUniqueVec {zero} tt = [] , []
--  permToUniqueVec {suc n} (fst , snd) = {!  permToUniqueVec {n} (snd) !}
--
--  uniqueVecToPerm : ∀ {n} → Vec (Fin n) n → Permutation n
--  uniqueVecToPerm {n} v = {!   !}

module Pair where
  toFin : ∀ {n m} → Fin n × Fin m → Fin (n * m)
  toFin (fst , snd) = combine fst snd

  fromFin : ∀ {n m} → Fin (n * m) → Fin n × Fin m
  fromFin {m = m} i = remQuot m i

  inverse : ∀ {n m} → Inverseᵇ _≡_ _≡_ (toFin {n} {m}) (fromFin {n} {m})
  inverse {n} {m} .proj₁ {v} refl = combine-remQuot {n} m v
  inverse .proj₂ {a , b} refl = remQuot-combine a b

not : Permutation 2
not = # 0 , # 0 , tt

flip : Permutation 4
flip = # 3 , # 1 , # 1 , # 0 , tt

xorL : Permutation 4
xorL = # 1 , # 1 , # 1 , # 0 , tt

xorR : Permutation 4
xorR = # 2 , # 2 , # 1 , # 0 , tt

_ = # 0 ≡ apply.Apply not (# 1) ∋ refl
_ = # 1 ≡ apply.Apply not (# 0) ∋ refl

_ = Pair.toFin (#_ 0 {2}, #_ 0 {2}) ≡ apply.Apply flip (Pair.toFin (#_ 0 {2}, #_ 0 {2})) ∋ refl
_ = Pair.toFin (#_ 1 {2}, #_ 0 {2}) ≡ apply.Apply flip (Pair.toFin (#_ 0 {2}, #_ 1 {2})) ∋ refl
_ = Pair.toFin (#_ 0 {2}, #_ 1 {2}) ≡ apply.Apply flip (Pair.toFin (#_ 1 {2}, #_ 0 {2})) ∋ refl
_ = Pair.toFin (#_ 1 {2}, #_ 1 {2}) ≡ apply.Apply flip (Pair.toFin (#_ 1 {2}, #_ 1 {2})) ∋ refl

_ = Pair.toFin (#_ 0 {2}, #_ 0 {2}) ≡ apply.Apply xorL (Pair.toFin (#_ 0 {2}, #_ 0 {2})) ∋ refl
_ = Pair.toFin (#_ 1 {2}, #_ 1 {2}) ≡ apply.Apply xorL (Pair.toFin (#_ 0 {2}, #_ 1 {2})) ∋ refl
_ = Pair.toFin (#_ 1 {2}, #_ 0 {2}) ≡ apply.Apply xorL (Pair.toFin (#_ 1 {2}, #_ 0 {2})) ∋ refl
_ = Pair.toFin (#_ 0 {2}, #_ 1 {2}) ≡ apply.Apply xorL (Pair.toFin (#_ 1 {2}, #_ 1 {2})) ∋ refl

_ = Pair.toFin (#_ 0 {2}, #_ 0 {2}) ≡ apply.Apply xorR (Pair.toFin (#_ 0 {2}, #_ 0 {2})) ∋ refl
_ = Pair.toFin (#_ 0 {2}, #_ 1 {2}) ≡ apply.Apply xorR (Pair.toFin (#_ 0 {2}, #_ 1 {2})) ∋ refl
_ = Pair.toFin (#_ 1 {2}, #_ 1 {2}) ≡ apply.Apply xorR (Pair.toFin (#_ 1 {2}, #_ 0 {2})) ∋ refl
_ = Pair.toFin (#_ 1 {2}, #_ 0 {2}) ≡ apply.Apply xorR (Pair.toFin (#_ 1 {2}, #_ 1 {2})) ∋ refl

reverse-by-case : ∀ {n} → Permutation n
reverse-by-case {zero} = tt
reverse-by-case {suc n} = zero , reverse-by-case {n}
-- Can be one-lined: Fin!ToPerm n (Data.Fin.cast (sym (∸-suc (>-nonZero⁻¹ (n !) {{n !≢0}}))) zero)

_ = (                  tt) ≡ (Fin!ToPerm 0 ∘ apply.Apply reverse-by-case ∘ PermToFin! 0) (                  tt) ∋ refl
_ = (            # 0 , tt) ≡ (Fin!ToPerm 1 ∘ apply.Apply reverse-by-case ∘ PermToFin! 1) (            # 0 , tt) ∋ refl
_ = (      # 0 , # 0 , tt) ≡ (Fin!ToPerm 2 ∘ apply.Apply reverse-by-case ∘ PermToFin! 2) (      # 1 , # 0 , tt) ∋ refl
_ = (# 0 , # 1 , # 0 , tt) ≡ (Fin!ToPerm 3 ∘ apply.Apply reverse-by-case ∘ PermToFin! 3) (# 2 , # 0 , # 0 , tt) ∋ refl

-- Also known as Grade or ⍋
--invertPerm : ∀ {n} → Permutation n → Permutation n
--invertPerm {zero} tt = tt
--invertPerm {suc n} (fst , snd) = {!  move the 0 right `fst` times !} (0 , invertPerm snd)

open VecFresh
permMat = λ n → Vec# (Fin n) (λ x y → x ≡ y → ⊥) n

--permToPermMat : ∀ {n} → Permutation n → permMat n
--permToPermMat {zero} tt = []
--permToPermMat {suc n} (fst , snd) = cons zero (map {!   !} {!   !} {n} (permToPermMat {n} snd)) {!   !}

--transpose : ∀ {n} → permMat n → permMat n
--transpose {zero} [] = []
--transpose {suc n} (cons as ass r) = map {!   !} {!   !} {!   !}


module ENUM where
  open import Data.Integer renaming (ℤ to int)
  open import Data.Integer.Properties
  open import Data.Sum
  open import Data.Product
  open import Function

  data [_]_≡_ (n : ℕ) : Fin n → Fin n → Set where
    reflFin : (x : Fin n) → [ n ] x ≡ x

  reflToReflFin : (n : ℕ) → (x y : Fin n) → x ≡ y → [ n ] x ≡ y
  reflToReflFin n x y refl = reflFin x

  reflFinToRefl : (n : ℕ) → (x y : Fin n) → [ n ] x ≡ y → x ≡ y
  reflFinToRefl n x y (reflFin x₁) = refl

  unReflFin : (n : ℕ) → (x : Fin n) → ([ n ] x ≡ x) → Fin n
  unReflFin n x (reflFin x₁) = x₁
