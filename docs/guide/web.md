# Web pages

A program can run on a web page. It shows a page, waits for something to happen, and shows the next one. Build it into a folder of files that any web server can serve:

```
./trellis --web examples/counter out
python3 -m http.server --directory out
```

A program whose `main` uses `Page` is built only this way: `./trellis` without `--web` refuses it. This needs Node as well as clang. The browser needs JSPI, which recent versions of the major browsers have. The program is optimised as a native one is, and uses SIMD.

For an app, use the [web UI library](ui.md), where events are values of your own types. This page is what it is built on.

## A counter by hand

```typescript
shell module main exports main;

import Page, show, next, Clicked, Changed, Received, Moved from shell module standard/browser;
import Html, Text, Element, Attr, OnClick from pure module standard/html;
import toString from pure module standard/number;

main: () => void uses Page
main = () => { loop(0); };

loop: (integer) => void uses Page
loop = (count) => {
  show(view(count));
  changed = match next() {
    Clicked(name) then step(count, name)
    Changed(name, text) then count
    Received(tag, reply) then count
    Moved(address) then count
  };
  return loop(changed);
};

view: (integer) => Html
view = (count) => Element("div", [], [
  Element("p", [], [Text("Clicked " + toString(count) + " times")]),
  Element("button", [OnClick("add")], [Text("Add one")]),
  Element("button", [OnClick("reset")], [Text("Reset")])
]);

step: (integer, string) => integer
step = (count, name) => {
  if (name == "add") { return count + 1; }
  return 0;
};
```

## A larger one

[Book search](books/) is published with these pages. It searches a JSON file of books and keeps a reading list in the browser. [Its source](https://github.com/scootfoundation/trellis-lang/tree/main/examples/books) keeps the decisions in pure modules, so a test drives the whole app with events of its own, including a reply that arrives late. It is built with the [web UI library](ui.md). Files in a program's `static/` folder are copied into what is built.

## The standard/html module

`import Html, Text, Element, Attr, OnClick, OnInput, render from pure module standard/html;`

A page is plain data: `Text(words)`, or `Element(tag, attributes, children)`. An attribute is `Attr(name, value)`, `OnClick(name)` or `OnInput(name)`. Words and values are escaped. A tag or attribute name is a letter followed by letters, digits, `-`, `_`, `:` or `.`; `render` leaves out an attribute with any other name, and gives only the children of an element with any other tag. A name such as `onclick` passes, so do not build names from what someone typed. `render` gives the HTML text.

## The standard/browser module

`import Page, Event, Clicked, Changed, Received, Moved, show, next from shell module standard/browser;` in a `shell` module.

| Name | What it does |
| --- | --- |
| `show(page)` | Puts the page on screen. Elements that stay are kept, so typing is not interrupted. |
| `next()` | Waits, then gives `Clicked(name)`, `Changed(name, text)` for typing, `Received(tag, reply)`, or `Moved(address)` |
| `Page.fetch(tag, url)` | Starts a request. The reply arrives later through `next`, with `None` if it failed. |
| `Page.keep(name, text)` | Keeps text in the browser |
| `Page.kept(name)` | What was kept, or `None` |
| `Page.address()` | The address: what comes after the `#` in the browser's, or `""` |
| `Page.go(address)` | Changes the address. `Moved` follows, unless it was already there. |

A link to `#books` changes the address too, and so does the back button.

Submitting a form never loads another page. The [web UI library](ui.md) also reports forms, keys and checkboxes.

Every operation is in the `Page` effect, so a test can handle it and drive the program with events of its own. `standard/html` and `standard/browser` come with Trellis.
